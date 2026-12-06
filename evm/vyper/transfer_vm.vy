# pragma version 0.4.3
# SPDX-License-Identifier: AGPL-3.0-or-later
# NONOS Operating System
"""
@title The row rules' stack machine
@notice Runs transfer_rules.PROG on the claims at z (cur) and gz (next): each
        rule's value, times the next power of alpha, is added to its row
        set's sum, which the caller divides by Z_S(z). Ops are those of
        air8's emit_vyper_transfer.
"""

import f3
import transfer_rules as R

P: constant(uint256) = 18446744069414584321
MASK: constant(uint256) = 18446744073709551615


@internal
@view
def run(tz: uint256[153], tgz: uint256[153], words: uint256[66], alpha: uint256[3], pw0: uint256[3]) -> (uint256[126], uint256[3]):
    sets: uint256[126] = empty(uint256[126])
    pw: uint256[3] = pw0
    st: uint256[48] = empty(uint256[48])
    sp: uint256 = 0
    aid: uint256 = 0
    for i: uint256 in range(48, 53):
        if words[i] != 0:
            aid = 1
    t: uint256 = 0
    prog: uint256[R.PROG_WORDS] = R.PROG
    consts: uint256[R.CONSTS_WORDS] = R.CONSTS
    for word: uint256 in prog:
        for j: uint256 in range(16):
            if t == R.OPS:
                break
            t += 1
            op: uint256 = (word >> (16 * j)) & 65535
            code: uint256 = op >> 12
            x: uint256 = op & 4095
            if code == 0:
                st[3 * sp] = tz[3 * x]
                st[3 * sp + 1] = tz[3 * x + 1]
                st[3 * sp + 2] = tz[3 * x + 2]
                sp += 1
            elif code == 1:
                st[3 * sp] = tgz[3 * x]
                st[3 * sp + 1] = tgz[3 * x + 1]
                st[3 * sp + 2] = tgz[3 * x + 2]
                sp += 1
            elif code <= 4:
                v: uint256 = aid
                if code == 2:
                    v = (consts[x // 4] >> (64 * (x % 4))) & MASK
                elif code == 3:
                    v = words[x]
                st[3 * sp] = v
                st[3 * sp + 1] = 0
                st[3 * sp + 2] = 0
                sp += 1
            elif code <= 7:
                a: uint256 = 3 * (sp - 2)
                b: uint256 = 3 * (sp - 1)
                if code == 5:
                    st[a], st[a + 1], st[a + 2] = f3.add3(st[a], st[a + 1], st[a + 2], st[b], st[b + 1], st[b + 2])
                elif code == 6:
                    st[a], st[a + 1], st[a + 2] = f3.sub3(st[a], st[a + 1], st[a + 2], st[b], st[b + 1], st[b + 2])
                else:
                    st[a], st[a + 1], st[a + 2] = f3.mul3(st[a], st[a + 1], st[a + 2], st[b], st[b + 1], st[b + 2])
                sp -= 1
            else:
                sp -= 1
                u0: uint256 = 0
                u1: uint256 = 0
                u2: uint256 = 0
                u0, u1, u2 = f3.mul3(pw[0], pw[1], pw[2], st[3 * sp], st[3 * sp + 1], st[3 * sp + 2])
                sets[3 * x] = (sets[3 * x] + u0) % P
                sets[3 * x + 1] = (sets[3 * x + 1] + u1) % P
                sets[3 * x + 2] = (sets[3 * x + 2] + u2) % P
                pw[0], pw[1], pw[2] = f3.mul3(pw[0], pw[1], pw[2], alpha[0], alpha[1], alpha[2])
    return sets, pw
