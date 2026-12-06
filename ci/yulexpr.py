# NONOS Operating System (AGPL-3.0-or-later)
"""ci/vyexpr.py's builder with a Yul backend: the same values (three
expressions, "0" a known zero), each temporary in a memory slot at a constant
address, so a long straight line never runs into Yul's stack limit. Inputs
named like Vyper's (`tz[7]`, `words[3]`) are read from calldata at the
offsets `arrays` gives; `aid` is a memory word.

Sums and differences are reduced lazily: each temporary carries a bound, a
multiple of p, inputs and products at 1. A sum is a plain add and a
difference adds the multiple of p above its subtrahend while the bound stays
at most LAZY; a product's operands are then below 2^70, its terms below
2^140, and it reduces. `out` reduces a value before it leaves the part."""

import heapq
import re

P = "0xFFFFFFFF00000001"
REF = re.compile(r"([a-z0-9_]+)\[(\d+)\]")
LAZY = 64


def _stored(line):
    """(slot, expression) if the line is one statement `mstore(slot, e)`."""
    s = line.strip()
    m = re.match(r"mstore\((\d+), ", s)
    if not m:
        return None
    depth = 0
    for i in range(len("mstore"), len(s)):
        depth += (s[i] == "(") - (s[i] == ")")
        if depth == 0:
            return (int(m.group(1)), s[m.end():i]) if i == len(s) - 1 else None
    return None


def inline_once(lines, lo, hi):
    """Each slot in [lo, hi) written by a line of its own and read once, on a
    later line, has its expression moved into that read. Every slot is
    written once and its expression reads only such slots, calldata and
    constants, so evaluating it later gives the same value; the memory
    round trip goes."""
    ref = re.compile(r"mload\((\d+)\)")
    reads, home = {}, {}
    for n, ln in enumerate(lines):
        for a in ref.findall(ln):
            reads[int(a)] = reads.get(int(a), 0) + 1
        st = _stored(ln)
        if st and lo <= st[0] < hi:
            home[st[0]] = n
    pure = lambda e: all(lo <= int(a) < hi for a in ref.findall(e))  # noqa: E731
    expr, gone = {}, set()
    for n, ln in enumerate(lines):
        ln = ref.sub(lambda m: f"{expr[int(m.group(1))]}" if int(m.group(1)) in expr else m.group(0), ln)
        lines[n] = ln
        st = _stored(ln)
        if st and lo <= st[0] < hi and reads.get(st[0]) == 1 and home.get(st[0]) == n and pure(st[1]):
            expr[st[0]] = st[1]
            gone.add(n)
    return [ln for n, ln in enumerate(lines) if n not in gone]


class YulCode:
    def __init__(self, arrays, slots=0x2000, aid=0x1fe0, call=False, scratch=0x80, inline=0):
        """call: extension products by a call to MUL3, smaller code than
        inline, where few calldata arguments leave the stack room; the first
        `inline` of them inline all the same, as many as the code limit
        allows."""
        self.lines, self.next, self.arrays, self.aid, self.call = [], slots, arrays, aid, call
        self.inline = inline
        self.base, self.scratch = slots, scratch
        self.bound = {}

    def compact(self, text, to=None):
        """text with this builder's slots renumbered by liveness: a slot's
        address is reused once the line holding its last read is done, never
        within one line, so a statement's reads all precede its writes. The
        code is straight-line; memory, whose cost is quadratic, ends at the
        most slots live at once rather than at every temporary ever made. The
        slots move to `to` when given."""
        lo, hi = self.base, self.next
        slot = re.compile(r"(mload|mstore)\((\d+)")
        lines = inline_once(text.split("\n"), lo, hi)
        last = {}
        for n, ln in enumerate(lines):
            for op, a in slot.findall(ln):
                if lo <= int(a) < hi:
                    last[int(a)] = n
        new, free, top = {}, [], lo if to is None else to
        for n, ln in enumerate(lines):
            for op, a in slot.findall(ln):
                a = int(a)
                if lo <= a < hi and a not in new:
                    assert op == "mstore", f"slot {a} read before it is written"
                    if free:
                        new[a] = heapq.heappop(free)
                    else:
                        new[a], top = top, top + 32
            lines[n] = slot.sub(lambda m: f"{m.group(1)}({new.get(int(m.group(2)), int(m.group(2)))}"
                                if lo <= int(m.group(2)) < hi else m.group(0), ln)
            for a, end in last.items():
                if end == n:
                    heapq.heappush(free, new[a])
        return "\n".join(lines)

    def b(self, e):
        """The bound of a value, in multiples of p."""
        return self.bound.get(self.y(e), 1)

    def out(self, e):
        """The value reduced below p."""
        return f"mod({self.y(e)}, {P})" if self.b(e) > 1 else self.y(e)

    def y(self, e):
        """A Vyper atom as Yul."""
        if e == "aid":
            return f"mload({self.aid})"
        m = REF.fullmatch(e)
        if m:
            return f"calldataload({self.arrays[m.group(1)] + 32 * int(m.group(2))})"
        return e

    def lin(self, terms):
        """sum k x mod p for (k, x) with small k."""
        out = None
        for k, x in terms:
            t = self.y(x) if k == 1 else f"mul({k}, {self.y(x)})"
            out = t if out is None else f"add({out}, {t})"
        return f"mod({out}, {P})"

    def muladd(self, x, c, s):
        return f"addmod(mulmod({self.y(x)}, {c}, {P}), {self.y(s)}, {P})"

    def temp(self, exprs, bounds=None):
        out = []
        for i, e in enumerate(exprs):
            self.lines.append(f"mstore({self.next}, {e})")
            out.append(f"mload({self.next})")
            if bounds and bounds[i] > 1:
                self.bound[out[-1]] = bounds[i]
            self.next += 32
        return out

    def add(self, a, b):
        exprs, bounds = [], []
        for x, y in zip(a, b):
            if x == "0" or y == "0":
                e = y if x == "0" else x
                exprs.append(self.y(e))
                bounds.append(self.b(e))
            elif self.b(x) + self.b(y) <= LAZY:
                exprs.append(f"add({self.y(x)}, {self.y(y)})")
                bounds.append(self.b(x) + self.b(y))
            else:
                exprs.append(f"addmod({self.y(x)}, {self.y(y)}, {P})")
                bounds.append(1)
        return self.temp(exprs, bounds)

    def sub(self, a, b):
        exprs, bounds = [], []
        for x, y in zip(a, b):
            if y == "0":
                exprs.append(self.y(x))
                bounds.append(self.b(x))
            elif x != "0" and self.b(x) + self.b(y) <= LAZY:
                exprs.append(f"add({self.y(x)}, sub({self.b(y) * int(P, 16)}, {self.y(y)}))")
                bounds.append(self.b(x) + self.b(y))
            else:
                exprs.append(f"addmod({self.out(x)}, sub({P}, {self.out(y)}), {P})")
                bounds.append(1)
        return self.temp(exprs, bounds)

    def mul(self, a, b):
        if a[1:] == ["0", "0"]:
            a, b = b, a
        if b[1:] == ["0", "0"]:
            return self.temp(["0" if x == "0" else f"mulmod({self.y(x)}, {self.y(b[0])}, {P})" for x in a])
        a0, a1, a2 = (self.y(e) for e in a)
        b0, b1, b2 = (self.y(e) for e in b)
        self.inline -= 1
        if self.call and self.inline < 0:
            s = self.next
            self.lines.append(f"{{ let c0, c1, c2 := mul3({a0}, {a1}, {a2}, {b0}, {b1}, {b2}) "
                              f"mstore({s}, c0) mstore({s + 32}, c1) mstore({s + 64}, c2) }}")
            self.next += 96
            return [f"mload({s})", f"mload({s + 32})", f"mload({s + 64})"]
        # Inline, each operand a single load: products below 2^128, sums
        # below 2^131.
        return self.temp([
            f"mod(add(mul({a0}, {b0}), shl(1, add(mul({a1}, {b2}), mul({a2}, {b1})))), {P})",
            f"mod(add(add(mul({a0}, {b1}), mul({a1}, {b0})), shl(1, mul({a2}, {b2}))), {P})",
            f"mod(add(add(mul({a0}, {b2}), mul({a1}, {b1})), mul({a2}, {b0})), {P})"])

    def inv3(self, a):
        """1 / a for a nonzero: its adjugate over its norm, the norm inverted by
        the modexp precompile, its 192 bytes at `scratch`."""
        a0, a1, a2 = (self.y(e) for e in a)
        m = lambda x, y: f"mulmod({x}, {y}, {P})"  # noqa: E731
        c = self.temp([f"addmod({m(a0, a0)}, sub({P}, {m(2, m(a1, a2))}), {P})",
                       f"addmod({m(2, m(a2, a2))}, sub({P}, {m(a0, a1)}), {P})",
                       f"addmod({m(a1, a1)}, sub({P}, {m(a0, a2)}), {P})"])
        n = f"addmod({m(a0, c[0])}, {m(2, f'addmod({m(a1, c[2])}, {m(a2, c[1])}, {P})')}, {P})"
        s = self.scratch
        self.lines += [f"mstore({hex(s)}, 32) mstore({hex(s + 32)}, 32) mstore({hex(s + 64)}, 32)",
                       f"mstore({hex(s + 96)}, {n}) mstore({hex(s + 128)}, 0xFFFFFFFEFFFFFFFF) mstore({hex(s + 160)}, {P})",
                       f"if iszero(staticcall(gas(), 5, {hex(s)}, 192, {hex(s)}, 32)) {{ revert(0, 0) }}"]
        return self.temp([m(x, f"mload({hex(s)})") for x in c])

    def inverse_all(self, ds):
        """Every 1 / d in one batch: prefix products, one inv3, back."""
        pre, run = [], ["1", "0", "0"]
        for d in ds:
            pre.append(run)
            run = d if run == ["1", "0", "0"] else self.mul(run, d)
        cur, out = self.inv3(run), [None] * len(ds)
        for i in reversed(range(len(ds))):
            out[i] = cur if i == 0 else self.mul(pre[i], cur)
            if i:
                cur = self.mul(cur, ds[i])
        return out


MUL3 = """function mul3(a0, a1, a2, b0, b1, b2) -> c0, c1, c2 {
                let q := 0xFFFFFFFF00000001
                c0 := mod(add(mul(a0, b0), shl(1, add(mul(a1, b2), mul(a2, b1)))), q)
                c1 := mod(add(add(mul(a0, b1), mul(a1, b0)), shl(1, mul(a2, b2))), q)
                c2 := mod(add(add(mul(a0, b2), mul(a1, b1)), mul(a2, b0)), q)
            }"""
