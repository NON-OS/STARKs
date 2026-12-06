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

import re

from yulcompact import compact

P = "0xFFFFFFFF00000001"
REF = re.compile(r"([a-z0-9_]+)\[(\d+)\]")
LAZY = 64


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
        """text with this builder's slots compacted (yulcompact.compact)."""
        return compact(text, self.base, self.next, to)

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
