# pragma version 0.4.3
# SPDX-License-Identifier: AGPL-3.0-or-later
# NONOS Operating System
"""
@title The transfer AIR's Poseidon2 step at z
@notice The eight constraints of one Poseidon2 lane (air8/src/p2/rows.rs) on
        the claims at z and gz, the periodic columns' values at z given.
        Elements of F_p^3 travel as three consecutive uint256.
"""

import f3

P: constant(uint256) = 18446744069414584321
DIAG: constant(uint256[8]) = [18446744069414584319, 1, 2, 9223372034707292161, 3, 9223372034707292160, 18446744069414584318, 18446744069414584317]


@internal
@pure
def m4(x: uint256[12]) -> uint256[12]:
    """The circulant [2 3 1 1] on four F_p^3 lanes."""
    o: uint256[12] = empty(uint256[12])
    for c: uint256 in range(3):
        a: uint256 = x[c]
        b: uint256 = x[3 + c]
        d: uint256 = x[6 + c]
        e: uint256 = x[9 + c]
        o[c] = (2 * a + 3 * b + d + e) % P
        o[3 + c] = (a + 2 * b + 3 * d + e) % P
        o[6 + c] = (a + b + 2 * d + 3 * e) % P
        o[9 + c] = (3 * a + b + d + 2 * e) % P
    return o


@internal
@pure
def ext_layer(x: uint256[24]) -> uint256[24]:
    lo: uint256[12] = self.m4([x[0], x[1], x[2], x[3], x[4], x[5], x[6], x[7], x[8], x[9], x[10], x[11]])
    hi: uint256[12] = self.m4([x[12], x[13], x[14], x[15], x[16], x[17], x[18], x[19], x[20], x[21], x[22], x[23]])
    o: uint256[24] = empty(uint256[24])
    for i: uint256 in range(12):
        s: uint256 = lo[i] + hi[i]
        o[i] = (lo[i] + s) % P
        o[12 + i] = (hi[i] + s) % P
    return o


@internal
@pure
def sbox(a0: uint256, a1: uint256, a2: uint256) -> (uint256, uint256, uint256):
    b0: uint256 = 0
    b1: uint256 = 0
    b2: uint256 = 0
    b0, b1, b2 = f3.mul3(a0, a1, a2, a0, a1, a2)
    c0: uint256 = 0
    c1: uint256 = 0
    c2: uint256 = 0
    c0, c1, c2 = f3.mul3(b0, b1, b2, b0, b1, b2)
    c0, c1, c2 = f3.mul3(c0, c1, c2, b0, b1, b2)
    return f3.mul3(c0, c1, c2, a0, a1, a2)


@internal
@pure
def step(cur: uint256[24], nxt: uint256[24], per: uint256[42]) -> uint256[24]:
    """p2's eight constraints: next (1 - LOAD) - LIN L - EXT E - INT I."""
    l: uint256[24] = self.ext_layer(cur)
    e: uint256[24] = cur
    for i: uint256 in range(8):
        e[3 * i], e[3 * i + 1], e[3 * i + 2] = self.sbox((e[3 * i] + per[3 * i]) % P, (e[3 * i + 1] + per[3 * i + 1]) % P, (e[3 * i + 2] + per[3 * i + 2]) % P)
    e = self.ext_layer(e)
    n: uint256[24] = cur
    n[0], n[1], n[2] = self.sbox((n[0] + per[0]) % P, (n[1] + per[1]) % P, (n[2] + per[2]) % P)
    s: uint256[3] = empty(uint256[3])
    for i: uint256 in range(8):
        for c: uint256 in range(3):
            s[c] = s[c] + n[3 * i + c]
    o: uint256[24] = empty(uint256[24])
    for i: uint256 in range(8):
        d: uint256 = DIAG[i]
        q0: uint256 = (n[3 * i] * d + s[0]) % P
        q1: uint256 = (n[3 * i + 1] * d + s[1]) % P
        q2: uint256 = (n[3 * i + 2] * d + s[2]) % P
        hold: uint256[3] = [(1 + P - per[33]) % P, (P - per[34]) % P, (P - per[35]) % P]
        t: uint256[3] = empty(uint256[3])
        t[0], t[1], t[2] = f3.mul3(nxt[3 * i], nxt[3 * i + 1], nxt[3 * i + 2], hold[0], hold[1], hold[2])
        for which: uint256 in range(3):
            v: uint256[3] = [l[3 * i], l[3 * i + 1], l[3 * i + 2]]
            if which == 1:
                v = [e[3 * i], e[3 * i + 1], e[3 * i + 2]]
            elif which == 2:
                v = [q0, q1, q2]
            u: uint256[3] = empty(uint256[3])
            u[0], u[1], u[2] = f3.mul3(per[24 + 3 * which], per[25 + 3 * which], per[26 + 3 * which], v[0], v[1], v[2])
            t[0], t[1], t[2] = f3.sub3(t[0], t[1], t[2], u[0], u[1], u[2])
        o[3 * i] = t[0]
        o[3 * i + 1] = t[1]
        o[3 * i + 2] = t[2]
    return o
