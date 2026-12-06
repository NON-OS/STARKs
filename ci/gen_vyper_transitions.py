# NONOS Operating System (AGPL-3.0-or-later)
"""Straight-line Vyper for the transfer's 49 transition constraints at z
(air8/src/p2/rows.rs and air8/src/shield/air.rs), on scalar locals.

    python3 ci/gen_vyper_transitions.py [--check]

Writes evm/vyper/p2_lane0.vy and p2_lane1.vy (each Poseidon2 lane's eight
constraints) and evm/vyper/transitions.vy (the other 33, and all 49 batched
by alpha^0..48 by Horner, with alpha^49 for the rules after them). With
--check, exits 1 if either differs."""

import os

from vyexpr import Code
from vygen import P, ROOT, emit

OUT = [os.path.join(ROOT, "evm", "vyper", f) for f in ("p2_lane0.vy", "p2_lane1.vy", "transitions.vy")]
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


def sbox(k, a):
    b = k.mul(a, a)
    c = k.mul(b, b)
    return k.mul(k.mul(c, b), a)


def external(k, v):
    """Poseidon2's external layer: M4 on each half, then each half plus the
    sum of both."""
    m = [k.temp([k.lin([(w, q[i][c]) for i, w in enumerate(row)]) for c in range(3)])
         for q in (v[:4], v[4:]) for row in M4]
    return ([k.temp([k.lin([(2, m[i][c]), (1, m[4 + i][c])]) for c in range(3)]) for i in range(4)]
            + [k.temp([k.lin([(1, m[i][c]), (2, m[4 + i][c])]) for c in range(3)]) for i in range(4)])


def lane_values(k, ln):
    """Lane ln's eight constraints on builder k."""
    x = [[f"tz[{24 * ln + 3 * j + c}]" for c in range(3)] for j in range(8)]
    nx = [[f"tgz[{24 * ln + 3 * j + c}]" for c in range(3)] for j in range(8)]
    rc = [[f"per[{3 * j + c}]" for c in range(3)] for j in range(8)]
    li = external(k, x)
    ext = external(k, [sbox(k, k.add(x[j], rc[j])) for j in range(8)])
    n = [sbox(k, k.add(x[0], rc[0]))] + x[1:]
    s = k.temp([k.lin([(1, n[j][c]) for j in range(8)]) for c in range(3)])
    q = [k.temp([k.muladd(n[j][c], DIAG[j], s[c]) for c in range(3)]) for j in range(8)]
    hold = k.sub(["1", "0", "0"], ["per[33]", "per[34]", "per[35]"])
    sel = [[f"per[{3 * (8 + w) + c}]" for c in range(3)] for w in range(3)]
    outs = []
    for j in range(8):
        u = [k.mul(sel[0], li[j]), k.mul(sel[1], ext[j]), k.mul(sel[2], q[j])]
        outs.append(k.sub(k.mul(nx[j], hold), k.add(k.add(u[0], u[1]), u[2])))
    return outs


def lane(ln):
    k = Code()
    outs = lane_values(k, ln)
    k.lines.append("    o: uint256[24] = empty(uint256[24])")
    k.lines += [f"    o[{3 * j + c}] = {outs[j][c]}" for j in range(8) for c in range(3)]
    k.lines.append("    return o")
    return (HEAD.format(title=f"Poseidon2 lane {ln}'s transition constraints at z",
                        notice="p2's eight constraints, next (1 - LOAD) - LIN L - EXT E - INT I,\n"
                               f"        on lane {ln}'s claims at z and gz (columns {8 * ln} to {8 * ln + 7}),\n"
                               "        the periodic columns at z given.")
            + "def lane(tz: uint256[153], tgz: uint256[153], per: uint256[42]) -> uint256[24]:\n"
            + "\n".join(k.lines) + "\n")


def batch_values(k):
    """The other 33 constraints and all 49 batched by Horner in alpha, and
    alpha^49, on builder k."""
    tz = lambda col: [f"tz[{3 * col + c}]" for c in range(3)]  # noqa: E731
    tg = lambda col: [f"tgz[{3 * col + c}]" for c in range(3)]  # noqa: E731
    diff = k.sub
    v = [[f"lane{t // 8}[{3 * (t % 8) + c}]" for c in range(3)] for t in range(16)]
    v += [diff(tg(col), tz(col)) for col in range(30, 49)]
    hold = k.sub(["1", "0", "0"], ["per[33]", "per[34]", "per[35]"])
    v += [k.mul(hold, diff(tg(col), tz(col))) for col in (26, 27, 28, 29)]
    v += [k.mul(tz(col), diff(tz(col), ["1", "0", "0"])) for col in (24, 25, 47, 48, 49)]
    v += [k.mul(tz(47 + j), tz(42 + j)) for j in (0, 1)]
    d = k.sub(k.sub(tg(50), k.add(tz(50), tz(50))), tg(49))
    last = [f"per[{36 + c}]" for c in range(3)]
    v.append(k.mul(k.sub(["1", "0", "0"], last), d))
    v.append(k.mul(last, diff(tg(50), tg(49))))
    v.append(k.mul([f"per[{39 + c}]" for c in range(3)], tz(49)))
    assert len(v) == 49
    al = [f"alpha[{c}]" for c in range(3)]
    acc = v[48]
    for t in reversed(range(48)):
        acc = k.add(k.mul(acc, al), v[t])
    a2 = k.mul(al, al)
    a4 = k.mul(a2, a2)
    a8 = k.mul(a4, a4)
    a16 = k.mul(a8, a8)
    a32 = k.mul(a16, a16)
    return acc, k.mul(k.mul(a32, a16), al)


def batch():
    k = Code()
    acc, pw = batch_values(k)
    k.lines.append(f"    return [{', '.join(acc)}], [{', '.join(pw)}]")
    return (HEAD.format(title="The transfer's transition constraints at z, batched",
                        notice="The 16 Poseidon2 values p2_lane0.vy and p2_lane1.vy give, the other\n"
                               "        33 constraints, all batched by alpha^0..48, and alpha^49.")
            + "def transitions(lane0: uint256[24], lane1: uint256[24], per: uint256[42], tz: uint256[153], tgz: uint256[153], "
              "alpha: uint256[3]) -> (uint256[3], uint256[3]):\n"
            + "\n".join(k.lines) + "\n")


if __name__ == "__main__":
    emit(list(zip(OUT, (lane(0), lane(1), batch()))))
