# pragma version 0.4.3
# SPDX-License-Identifier: AGPL-3.0-or-later
# NONOS Operating System
"""
@title The transfer AIR's composition at z
@notice H(z) from the claims at z and gz, as stark8/src/stark/verify.rs
        computes it: the 49 transition constraints times Z_exempt(z) / (z^n - 1),
        each row rule (transfer_rules.PROG) over its set's Z_S(z), the one
        boundary over z - 1, by the powers of alpha in that order. Every
        inverse is taken in one batch.
"""

import f3
import transfer_rules as R
import transfer_step as S
import transfer_periodic as PER
import transfer_vm as VM
import transfer_div as D

P: constant(uint256) = 18446744069414584321


@internal
@view
def transitions(z: uint256[3], tz: uint256[153], tgz: uint256[153], alpha: uint256[3]) -> (uint256[3], uint256[3]):
    """The 49 transition constraints at (z, gz), batched by alpha^0..48, and
    alpha^49 for the rules that follow."""
    per: uint256[42] = PER.periodic_at(z)
    acc: uint256[3] = empty(uint256[3])
    pw: uint256[3] = [1, 0, 0]
    vals: uint256[147] = empty(uint256[147])
    for lane: uint256 in range(2):
        cur: uint256[24] = empty(uint256[24])
        nxt: uint256[24] = empty(uint256[24])
        for i: uint256 in range(24):
            cur[i] = tz[24 * lane + i]
            nxt[i] = tgz[24 * lane + i]
        o: uint256[24] = S.step(cur, nxt, per)
        for i: uint256 in range(24):
            vals[24 * lane + i] = o[i]
    k: uint256 = 48
    for col: uint256 in range(30, 49):
        for c: uint256 in range(3):
            vals[k + c] = (tgz[3 * col + c] + P - tz[3 * col + c]) % P
        k += 3
    hold: uint256[3] = [(1 + P - per[33]) % P, (P - per[34]) % P, (P - per[35]) % P]
    for col: uint256 in [26, 27, 28, 29]:
        vals[k], vals[k + 1], vals[k + 2] = f3.mul3(hold[0], hold[1], hold[2], (tgz[3 * col] + P - tz[3 * col]) % P, (tgz[3 * col + 1] + P - tz[3 * col + 1]) % P, (tgz[3 * col + 2] + P - tz[3 * col + 2]) % P)
        k += 3
    for col: uint256 in [24, 25, 47, 48, 49]:
        vals[k], vals[k + 1], vals[k + 2] = f3.mul3(tz[3 * col], tz[3 * col + 1], tz[3 * col + 2], (tz[3 * col] + P - 1) % P, tz[3 * col + 1], tz[3 * col + 2])
        k += 3
    for j: uint256 in range(2):
        vals[k], vals[k + 1], vals[k + 2] = f3.mul3(tz[3 * (47 + j)], tz[3 * (47 + j) + 1], tz[3 * (47 + j) + 2], tz[3 * (42 + j)], tz[3 * (42 + j) + 1], tz[3 * (42 + j) + 2])
        k += 3
    d: uint256[3] = empty(uint256[3])
    for c: uint256 in range(3):
        d[c] = (tgz[150 + c] + 3 * P - 2 * tz[150 + c] - tgz[147 + c]) % P
    last: uint256[3] = [per[36], per[37], per[38]]
    vals[k], vals[k + 1], vals[k + 2] = f3.mul3((1 + P - last[0]) % P, (P - last[1]) % P, (P - last[2]) % P, d[0], d[1], d[2])
    vals[k + 3], vals[k + 4], vals[k + 5] = f3.mul3(last[0], last[1], last[2], (tgz[150] + P - tgz[147]) % P, (tgz[151] + P - tgz[148]) % P, (tgz[152] + P - tgz[149]) % P)
    vals[k + 6], vals[k + 7], vals[k + 8] = f3.mul3(per[39], per[40], per[41], tz[147], tz[148], tz[149])
    for t: uint256 in range(49):
        u: uint256[3] = empty(uint256[3])
        u[0], u[1], u[2] = f3.mul3(pw[0], pw[1], pw[2], vals[3 * t], vals[3 * t + 1], vals[3 * t + 2])
        acc = [(acc[0] + u[0]) % P, (acc[1] + u[1]) % P, (acc[2] + u[2]) % P]
        pw[0], pw[1], pw[2] = f3.mul3(pw[0], pw[1], pw[2], alpha[0], alpha[1], alpha[2])
    return acc, pw


@internal
@view
def rules_and_rest(z: uint256[3], tz: uint256[153], tgz: uint256[153], words: uint256[66], alpha: uint256[3], acc: uint256[3], pw0: uint256[3]) -> uint256[3]:
    """H(z), given the transitions' batch and the next power of alpha."""
    sets: uint256[126] = empty(uint256[126])
    pw: uint256[3] = empty(uint256[3])
    sets, pw = VM.run(tz, tgz, words, alpha, pw0)
    return D.assemble(z, tz, acc, sets, pw)
