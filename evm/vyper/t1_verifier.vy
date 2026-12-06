# pragma version 0.4.3
# SPDX-License-Identifier: AGPL-3.0-or-later
# NONOS Operating System
"""
@title The T1 transfer verifier
@notice Verifies a compact transfer proof at the T1 set (spec/t1) for its 66
        public words, as stark8/src/stark/verify.rs does: the transcript, the
        five trees' multiproofs, DEEP and FRI per query, and the composition
        identity at z, H(z) = sum_j C_j(z) z^(stride j). The parts are
        separate contracts for the size limit; their addresses are fixed at
        deployment, and nothing here holds or changes state.
"""

import f3
import t1_consts as C

P: constant(uint256) = 18446744069414584321
M: constant(uint256) = 18446744073709551615
STRIDE: constant(uint256) = 4069


interface Replay:
    def replay(proof: Bytes[70000], words: uint256[66]) -> (uint256[3], uint256[3], uint256[330], uint256[9], uint256[26]): view
interface Merkle:
    def check(proof: Bytes[70000], pos: uint256[26]) -> uint256[130]: view
interface Rows:
    def rows(proof: Bytes[70000], offs: uint256[130], gammas: uint256[330]) -> uint256[234]: view
interface Deep:
    def deep(proof: Bytes[70000], pos: uint256[26], z: uint256[3], gammas: uint256[330], rows: uint256[234]) -> uint256[78]: view
interface Fri:
    def fri(proof: Bytes[70000], offs: uint256[130], pos: uint256[26], es: uint256[78], betas: uint256[9]) -> bool: view
interface Periodic:
    def periodic(z: uint256[3]) -> uint256[42]: view
interface Lane:
    def lane(cur: uint256[24], nxt: uint256[24], per: uint256[42]) -> uint256[24]: view
interface Transitions:
    def transitions(lanes: uint256[48], per: uint256[42], tz: uint256[153], tgz: uint256[153], alpha: uint256[3]) -> (uint256[3], uint256[3]): view
interface Part:
    def part(tz: uint256[153], tgz: uint256[153], words: uint256[66], alpha: uint256[3], pw0: uint256[3], sets0: uint256[126]) -> (uint256[126], uint256[3]): view
interface Inverses:
    def inverses(z: uint256[3]) -> uint256[66]: view
interface Rest:
    def rest(z: uint256[3], tz: uint256[153], acc: uint256[3], sets: uint256[126], pw: uint256[3], inv: uint256[132]) -> uint256[3]: view


# replay, merkle, rows, deep, fri, periodic, lane, transitions, four rule
# parts, two inverse halves, rest.
PARTS: immutable(address[15])


@deploy
def __init__(parts: address[15]):
    PARTS = parts


@internal
@view
def claims(proof: Bytes[70000], at: uint256) -> uint256[153]:
    """51 extension elements from the head; t1_deep.vy checks them canonical."""
    out: uint256[153] = empty(uint256[153])
    for i: uint256 in range(51):
        t: uint256 = convert(extract32(proof, at + 24 * i), uint256)
        out[3 * i] = t >> 192
        out[3 * i + 1] = (t >> 128) & M
        out[3 * i + 2] = (t >> 64) & M
    return out


@external
@view
def verify(proof: Bytes[70000], words: uint256[66]) -> bool:
    alpha: uint256[3] = empty(uint256[3])
    z: uint256[3] = empty(uint256[3])
    gammas: uint256[330] = empty(uint256[330])
    betas: uint256[9] = empty(uint256[9])
    pos: uint256[26] = empty(uint256[26])
    alpha, z, gammas, betas, pos = staticcall Replay(PARTS[0]).replay(proof, words)
    offs: uint256[130] = staticcall Merkle(PARTS[1]).check(proof, pos)
    rows: uint256[234] = staticcall Rows(PARTS[2]).rows(proof, offs, gammas)
    es: uint256[78] = staticcall Deep(PARTS[3]).deep(proof, pos, z, gammas, rows)
    assert staticcall Fri(PARTS[4]).fri(proof, offs, pos, es, betas), "fri"
    # The composition identity at z.
    tz: uint256[153] = self.claims(proof, C.AT_TRACE_Z)
    tgz: uint256[153] = self.claims(proof, C.AT_TRACE_GZ)
    per: uint256[42] = staticcall Periodic(PARTS[5]).periodic(z)
    lanes: uint256[48] = empty(uint256[48])
    for l: uint256 in range(2):
        cur: uint256[24] = empty(uint256[24])
        nxt: uint256[24] = empty(uint256[24])
        for i: uint256 in range(24):
            cur[i] = tz[24 * l + i]
            nxt[i] = tgz[24 * l + i]
        o: uint256[24] = staticcall Lane(PARTS[6]).lane(cur, nxt, per)
        for i: uint256 in range(24):
            lanes[24 * l + i] = o[i]
    acc: uint256[3] = empty(uint256[3])
    pw: uint256[3] = empty(uint256[3])
    acc, pw = staticcall Transitions(PARTS[7]).transitions(lanes, per, tz, tgz, alpha)
    sets: uint256[126] = empty(uint256[126])
    for k: uint256 in range(4):
        sets, pw = staticcall Part(PARTS[8 + k]).part(tz, tgz, words, alpha, pw, sets)
    inv: uint256[132] = empty(uint256[132])
    for h: uint256 in range(2):
        half: uint256[66] = staticcall Inverses(PARTS[12 + h]).inverses(z)
        for i: uint256 in range(66):
            inv[66 * h + i] = half[i]
    hz: uint256[3] = staticcall Rest(PARTS[14]).rest(z, tz, acc, sets, pw, inv)
    # sum_j C_j(z) (z^stride)^j, by Horner from the last chunk.
    zs: uint256[3] = [1, 0, 0]
    for b: uint256 in range(12):
        zs[0], zs[1], zs[2] = f3.mul3(zs[0], zs[1], zs[2], zs[0], zs[1], zs[2])
        if (STRIDE >> (11 - b)) & 1 == 1:
            zs[0], zs[1], zs[2] = f3.mul3(zs[0], zs[1], zs[2], z[0], z[1], z[2])
    c: uint256[3] = empty(uint256[3])
    for j: uint256 in range(C.CHUNKS):
        t: uint256 = convert(extract32(proof, C.AT_COMP_Z + 24 * (C.CHUNKS - 1 - j)), uint256)
        c[0], c[1], c[2] = f3.mul3(c[0], c[1], c[2], zs[0], zs[1], zs[2])
        c = [(c[0] + (t >> 192)) % P, (c[1] + ((t >> 128) & M)) % P, (c[2] + ((t >> 64) & M)) % P]
    assert c[0] == hz[0] and c[1] == hz[1] and c[2] == hz[2], "out of domain"
    return True
