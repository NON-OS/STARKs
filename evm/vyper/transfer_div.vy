# pragma version 0.4.3
# SPDX-License-Identifier: AGPL-3.0-or-later
# NONOS Operating System
"""
@title The composition's divisors at z
@notice Z_exempt(z) / (z^n - 1) for the transitions, each row set's Z_S(z)
        for its rules' batch, z - 1 for the boundary: all inverted in one
        batch, then H(z) assembled.
"""

import f3
import transfer_rules as R

P: constant(uint256) = 18446744069414584321
G: constant(uint256) = 17492915097719143606
# g^(n - 2q - 3): the first exempt row, for n = 2^12 and q = 26.
G_EXEMPT: constant(uint256) = 1046647158820985862
EXEMPT: constant(uint256) = 55
INVS: constant(uint256) = 44


@internal
@view
def minus(z: uint256[3], c: uint256) -> uint256[3]:
    return [(z[0] + P - c) % P, z[1], z[2]]


@internal
@view
def assemble(z: uint256[3], tz: uint256[153], acc: uint256[3], sets: uint256[126], pw: uint256[3]) -> uint256[3]:
    # The values to invert: z^n - 1, z - 1, then each Z_S(z).
    den: uint256[132] = empty(uint256[132])
    zn: uint256[3] = z
    for _: uint256 in range(12):
        zn[0], zn[1], zn[2] = f3.mul3(zn[0], zn[1], zn[2], zn[0], zn[1], zn[2])
    zn = self.minus(zn, 1)
    one: uint256[3] = self.minus(z, 1)
    for c: uint256 in range(3):
        den[c] = zn[c]
        den[3 + c] = one[c]
    starts: uint256[R.SETS + 1] = R.SET_START
    pts: uint256[R.POINTS_WORDS] = R.SET_POINTS
    for s: uint256 in range(42):
        q: uint256[3] = [1, 0, 0]
        for i: uint256 in range(starts[s], starts[s + 1], bound=64):
            m: uint256[3] = self.minus(z, (pts[i // 4] >> (64 * (i % 4))) & 18446744073709551615)
            q[0], q[1], q[2] = f3.mul3(q[0], q[1], q[2], m[0], m[1], m[2])
        for c: uint256 in range(3):
            den[6 + 3 * s + c] = q[c]
    # Batch inversion: prefix products, one inverse, back.
    pre: uint256[132] = empty(uint256[132])
    run: uint256[3] = [1, 0, 0]
    for i: uint256 in range(INVS):
        for c: uint256 in range(3):
            pre[3 * i + c] = run[c]
        run[0], run[1], run[2] = f3.mul3(run[0], run[1], run[2], den[3 * i], den[3 * i + 1], den[3 * i + 2])
    inv: uint256[3] = empty(uint256[3])
    inv[0], inv[1], inv[2] = f3.inv3(run[0], run[1], run[2])
    for j: uint256 in range(INVS):
        i: uint256 = INVS - 1 - j
        d0: uint256 = den[3 * i]
        d1: uint256 = den[3 * i + 1]
        d2: uint256 = den[3 * i + 2]
        den[3 * i], den[3 * i + 1], den[3 * i + 2] = f3.mul3(pre[3 * i], pre[3 * i + 1], pre[3 * i + 2], inv[0], inv[1], inv[2])
        inv[0], inv[1], inv[2] = f3.mul3(inv[0], inv[1], inv[2], d0, d1, d2)
    zg: uint256[3] = [1, 0, 0]
    gi: uint256 = G_EXEMPT
    for _: uint256 in range(EXEMPT):
        m: uint256[3] = self.minus(z, gi)
        zg[0], zg[1], zg[2] = f3.mul3(zg[0], zg[1], zg[2], m[0], m[1], m[2])
        gi = gi * G % P
    h: uint256[3] = empty(uint256[3])
    h[0], h[1], h[2] = f3.mul3(acc[0], acc[1], acc[2], zg[0], zg[1], zg[2])
    h[0], h[1], h[2] = f3.mul3(h[0], h[1], h[2], den[0], den[1], den[2])
    for s: uint256 in range(42):
        u: uint256[3] = empty(uint256[3])
        u[0], u[1], u[2] = f3.mul3(sets[3 * s], sets[3 * s + 1], sets[3 * s + 2], den[6 + 3 * s], den[7 + 3 * s], den[8 + 3 * s])
        h = [(h[0] + u[0]) % P, (h[1] + u[1]) % P, (h[2] + u[2]) % P]
    b: uint256[3] = empty(uint256[3])
    b[0], b[1], b[2] = f3.mul3(pw[0], pw[1], pw[2], tz[150], tz[151], tz[152])
    b[0], b[1], b[2] = f3.mul3(b[0], b[1], b[2], den[3], den[4], den[5])
    return [(h[0] + b[0]) % P, (h[1] + b[1]) % P, (h[2] + b[2]) % P]
