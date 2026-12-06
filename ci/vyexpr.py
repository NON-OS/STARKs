# NONOS Operating System (AGPL-3.0-or-later)
"""Straight-line F_p^3 code on scalar locals, for the Vyper generators. A value
is three expressions, "0" for a coordinate known to be zero; every operation
is unchecked and reduced at once, its inputs being below p (a sum of a few,
or a product of two, stays far below 2^256)."""

import re

# A literal, the id, or one element of an input array: used where it stands.
ATOM = re.compile(r"\d+|aid|[a-z0-9_]+\[\d+\]")


def lin(terms):
    """sum k x mod p for (k, x) with small k, unchecked."""
    out = None
    for k, x in terms:
        t = x if k == 1 else f"unsafe_mul({k}, {x})"
        out = t if out is None else f"unsafe_add({out}, {t})"
    return f"{out} % P"


class Code:
    def __init__(self):
        self.lines, self.n = [], 0

    def lin(self, terms):
        return lin(terms)

    def muladd(self, x, c, s):
        """x c + s, c a constant."""
        return f"unsafe_add(unsafe_mul({x}, {c}), {s}) % P"

    def temp(self, exprs):
        t, self.n = f"t{self.n}", self.n + 1
        self.lines += [f"    {t}_{c}: uint256 = {e}" for c, e in enumerate(exprs)]
        return [f"{t}_{c}" for c in range(3)]

    def let(self, exprs):
        return list(exprs) if all(ATOM.fullmatch(e) for e in exprs) else self.temp(exprs)

    def add(self, a, b):
        return self.let([y if x == "0" else x if y == "0" else f"unsafe_add({x}, {y}) % P"
                         for x, y in zip(a, b)])

    def sub(self, a, b):
        return self.let([x if y == "0" else f"unsafe_sub(unsafe_add({x}, P), {y}) % P"
                         for x, y in zip(a, b)])

    def mul(self, a, b):
        if a[1:] == ["0", "0"]:
            a, b = b, a
        if b[1:] == ["0", "0"]:
            return self.let(["0" if x == "0" else f"unsafe_mul({x}, {b[0]}) % P" for x in a])
        t = self.temp(["0"] * 3)
        self.lines.append(f"    {', '.join(t)} = f3.mul3({', '.join(a + b)})")
        return t
