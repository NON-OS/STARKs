# NONOS Operating System (AGPL-3.0-or-later)
"""ci/vyexpr.py's builder with a Yul backend: the same values (three
expressions, "0" a known zero), each temporary in a memory slot at a constant
address, so a long straight line never runs into Yul's stack limit. Inputs
named like Vyper's (`tz[7]`, `words[3]`) are read from calldata at the
offsets `arrays` gives; `aid` is a memory word."""

import re

P = "0xFFFFFFFF00000001"
REF = re.compile(r"([a-z0-9_]+)\[(\d+)\]")


class YulCode:
    def __init__(self, arrays, slots=0x2000, aid=0x1fe0):
        self.lines, self.next, self.arrays, self.aid = [], slots, arrays, aid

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

    def temp(self, exprs):
        out = []
        for e in exprs:
            self.lines.append(f"mstore({self.next}, {e})")
            out.append(f"mload({self.next})")
            self.next += 32
        return out

    def add(self, a, b):
        return self.temp([self.y(y) if x == "0" else self.y(x) if y == "0"
                          else f"addmod({self.y(x)}, {self.y(y)}, {P})" for x, y in zip(a, b)])

    def sub(self, a, b):
        return self.temp([self.y(x) if y == "0" else f"addmod({self.y(x)}, sub({P}, {self.y(y)}), {P})"
                          for x, y in zip(a, b)])

    def mul(self, a, b):
        if a[1:] == ["0", "0"]:
            a, b = b, a
        if b[1:] == ["0", "0"]:
            return self.temp(["0" if x == "0" else f"mulmod({self.y(x)}, {self.y(b[0])}, {P})" for x in a])
        # Inline, each operand a single load: products below 2^128, sums
        # below 2^131.
        a0, a1, a2 = (self.y(e) for e in a)
        b0, b1, b2 = (self.y(e) for e in b)
        return self.temp([
            f"mod(add(mul({a0}, {b0}), shl(1, add(mul({a1}, {b2}), mul({a2}, {b1})))), {P})",
            f"mod(add(add(mul({a0}, {b1}), mul({a1}, {b0})), shl(1, mul({a2}, {b2}))), {P})",
            f"mod(add(add(mul({a0}, {b2}), mul({a1}, {b1})), mul({a2}, {b0})), {P})"])


MUL3 = """function mul3(a0, a1, a2, b0, b1, b2) -> c0, c1, c2 {
                let q := 0xFFFFFFFF00000001
                c0 := mod(add(mul(a0, b0), shl(1, add(mul(a1, b2), mul(a2, b1)))), q)
                c1 := mod(add(add(mul(a0, b1), mul(a1, b0)), shl(1, mul(a2, b2))), q)
                c2 := mod(add(add(mul(a0, b2), mul(a1, b1)), mul(a2, b0)), q)
            }"""
