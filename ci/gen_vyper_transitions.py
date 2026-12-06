# NONOS Operating System (AGPL-3.0-or-later)
"""Straight-line Vyper for the transfer's 49 transition constraints at z
(air8/src/p2/rows.rs and air8/src/shield/air.rs), on scalar locals.

    python3 ci/gen_vyper_transitions.py [--check]

Writes evm/vyper/p2_lane.vy (one Poseidon2 lane's eight constraints, called
once a lane) and evm/vyper/transitions.vy (the other 33, and all 49 batched
by alpha^0..48 by Horner, with alpha^49 for the rules after them). With
--check, exits 1 if either differs."""

import os

from vygen import P, ROOT, emit

OUT = [os.path.join(ROOT, "evm", "vyper", f) for f in ("p2_lane.vy", "transitions.vy")]
DIAG = [P - 2, 1, 2, (P + 1) // 2, 3, P - (P + 1) // 2, P - 3, P - 4]
M4 = [(2, 3, 1, 1), (1, 2, 3, 1), (1, 1, 2, 3), (3, 1, 1, 2)]
HEAD = '''# pragma version 0.4.3
# SPDX-License-Identifier: AGPL-3.0-or-later
# NONOS Operating System
"""
@title {title} (generated)
@notice Written by ci/gen_vyper_transitions.py. {notice} Inputs must be
        canonical, which the caller checks: f3 is unchecked.
"""

import f3

P: constant(uint256) = 18446744069414584321


@external
@view
'''


class Code:
    """Lines on scalar locals; a value is a list of three expressions."""

    def __init__(self):
        self.lines, self.n = [], 0

    def let(self, exprs):
        t, self.n = f"t{self.n}", self.n + 1
        self.lines += [f"    {t}_{c}: uint256 = {e}" for c, e in enumerate(exprs)]
        return [f"{t}_{c}" for c in range(3)]

    def mul(self, a, b):
        t = self.let(["0"] * 3)
        self.lines.append(f"    {', '.join(t)} = f3.mul3({', '.join(a + b)})")
        return t

    def sbox(self, a):
        b = self.mul(a, a)
        c = self.mul(b, b)
        return self.mul(self.mul(c, b), a)

    def external(self, v):
        m = []
        for h in (0, 1):
            q = v[4 * h:4 * h + 4]
            for row in M4:
                m.append(self.let(["(" + " + ".join(f"{k} * {q[i][c]}" for i, k in enumerate(row)) + ") % P"
                                   for c in range(3)]))
        return ([self.let([f"(2 * {m[i][c]} + {m[4 + i][c]}) % P" for c in range(3)]) for i in range(4)]
                + [self.let([f"({m[i][c]} + 2 * {m[4 + i][c]}) % P" for c in range(3)]) for i in range(4)])


def lane():
    k = Code()
    x = [[f"cur[{3 * j + c}]" for c in range(3)] for j in range(8)]
    nx = [[f"nxt[{3 * j + c}]" for c in range(3)] for j in range(8)]
    rc = [[f"per[{3 * j + c}]" for c in range(3)] for j in range(8)]
    plus = lambda a, b: k.let([f"({a[c]} + {b[c]}) % P" for c in range(3)])  # noqa: E731
    lin = k.external(x)
    ext = k.external([k.sbox(plus(x[j], rc[j])) for j in range(8)])
    n = [k.sbox(plus(x[0], rc[0]))] + x[1:]
    s = k.let([f"({' + '.join(n[j][c] for j in range(8))}) % P" for c in range(3)])
    q = [k.let([f"({n[j][c]} * {DIAG[j]} + {s[c]}) % P" for c in range(3)]) for j in range(8)]
    hold = k.let(["(1 + P - per[33]) % P", "(P - per[34]) % P", "(P - per[35]) % P"])
    sel = [[f"per[{3 * (8 + w) + c}]" for c in range(3)] for w in range(3)]
    k.lines.append("    o: uint256[24] = empty(uint256[24])")
    for j in range(8):
        a = k.mul(nx[j], hold)
        u = [k.mul(sel[0], lin[j]), k.mul(sel[1], ext[j]), k.mul(sel[2], q[j])]
        k.lines += [f"    o[{3 * j + c}] = ({a[c]} + 3 * P - {u[0][c]} - {u[1][c]} - {u[2][c]}) % P"
                    for c in range(3)]
    k.lines.append("    return o")
    return (HEAD.format(title="One Poseidon2 lane's transition constraints at z",
                        notice="p2's eight constraints, next (1 - LOAD) - LIN L - EXT E - INT I,\n"
                               "        on one lane's claims at z and gz, the periodic columns at z given.")
            + "def lane(cur: uint256[24], nxt: uint256[24], per: uint256[42]) -> uint256[24]:\n"
            + "\n".join(k.lines) + "\n")


def batch():
    k = Code()
    tz = lambda col: [f"tz[{3 * col + c}]" for c in range(3)]  # noqa: E731
    tg = lambda col: [f"tgz[{3 * col + c}]" for c in range(3)]  # noqa: E731
    diff = lambda a, b: k.let([f"({a[c]} + P - {b[c]}) % P" for c in range(3)])  # noqa: E731
    v = [[f"lanes[{3 * t + c}]" for c in range(3)] for t in range(16)]
    v += [diff(tg(col), tz(col)) for col in range(30, 49)]
    hold = k.let(["(1 + P - per[33]) % P", "(P - per[34]) % P", "(P - per[35]) % P"])
    v += [k.mul(hold, diff(tg(col), tz(col))) for col in (26, 27, 28, 29)]
    v += [k.mul(tz(col), diff(tz(col), ["1", "0", "0"])) for col in (24, 25, 47, 48, 49)]
    v += [k.mul(tz(47 + j), tz(42 + j)) for j in (0, 1)]
    d = k.let([f"(tgz[{150 + c}] + 3 * P - 2 * tz[{150 + c}] - tgz[{147 + c}]) % P" for c in range(3)])
    last = [f"per[{36 + c}]" for c in range(3)]
    v.append(k.mul(k.let(["(1 + P - per[36]) % P", "(P - per[37]) % P", "(P - per[38]) % P"]), d))
    v.append(k.mul(last, diff(tg(50), tg(49))))
    v.append(k.mul([f"per[{39 + c}]" for c in range(3)], tz(49)))
    assert len(v) == 49
    al = [f"alpha[{c}]" for c in range(3)]
    acc = v[48]
    for t in reversed(range(48)):
        acc = k.let([f"({e} + {v[t][c]}) % P" for c, e in enumerate(k.mul(acc, al))])
    a2 = k.mul(al, al)
    a4 = k.mul(a2, a2)
    a8 = k.mul(a4, a4)
    a16 = k.mul(a8, a8)
    a32 = k.mul(a16, a16)
    pw = k.mul(k.mul(a32, a16), al)
    k.lines.append(f"    return [{', '.join(acc)}], [{', '.join(pw)}]")
    return (HEAD.format(title="The transfer's transition constraints at z, batched",
                        notice="The 16 Poseidon2 values p2_lane.vy gives, the other\n"
                               "        33 constraints, all batched by alpha^0..48, and alpha^49.")
            + "def transitions(lanes: uint256[48], per: uint256[42], tz: uint256[153], tgz: uint256[153], "
              "alpha: uint256[3]) -> (uint256[3], uint256[3]):\n"
            + "\n".join(k.lines) + "\n")


if __name__ == "__main__":
    emit(list(zip(OUT, (lane(), batch()))))
