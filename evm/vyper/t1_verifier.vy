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
    def replay(proof: Bytes[3002], words: uint256[66]) -> (uint256[3], uint256[3], uint256[330], uint256[9], uint256[26]): view
interface Merkle:
    def check(proof: Bytes[70000], pos: uint256[26]) -> uint256[135]: view
interface Rows:
    def rows(trace: Bytes[11032], comp: Bytes[6040], offs: uint256[135], gammas: uint256[330]) -> uint256[234]: view
interface Deep:
    def deep(proof: Bytes[3002], pos: uint256[26], z: uint256[3], gammas: uint256[330], rows: uint256[234]) -> (uint256[78], uint256[153], uint256[153]): view
interface Fri:
    def fri(last: Bytes[200], layers: Bytes[16248], offs: uint256[135], pos: uint256[26], es: uint256[78], betas: uint256[9]) -> bool: view
interface Periodic:
    def periodic(z: uint256[3]) -> uint256[42]: view
interface Lane:
    def lane(tz: uint256[153], tgz: uint256[153], per: uint256[42]) -> uint256[24]: view
interface Transitions:
    def transitions(lane0: uint256[24], lane1: uint256[24], per: uint256[42], tz: uint256[153], tgz: uint256[153], alpha: uint256[3]) -> (uint256[3], uint256[3]): view
interface Part:
    def part(tz: uint256[153], tgz: uint256[153], words: uint256[66], alpha: uint256[3], pw0: uint256[3], sets0: uint256[126]) -> (uint256[126], uint256[3]): view
interface Inverses:
    def inverses(z: uint256[3]) -> uint256[66]: view
interface Rest:
    def rest(z: uint256[3], tz: uint256[153], acc: uint256[3], sets: uint256[126], pw: uint256[3], inv1: uint256[66], inv2: uint256[66]) -> uint256[3]: view


# replay, merkle, rows, deep, fri, periodic, two lanes, transitions, four
# rule parts, two inverse halves, rest.
PARTS: immutable(address[16])


@deploy
def __init__(parts: address[16]):
    PARTS = parts


@external
@view
def verify(proof: Bytes[70000], words: uint256[66]) -> bool:
    alpha: uint256[3] = empty(uint256[3])
    z: uint256[3] = empty(uint256[3])
    gammas: uint256[330] = empty(uint256[330])
    betas: uint256[9] = empty(uint256[9])
    pos: uint256[26] = empty(uint256[26])
    # Each part gets the region it reads: the head, the trace and
    # composition leaves, the FRI leaves; a read past a region's last leaf
    # stays within the proof, its multiproof following.
    assert len(proof) > C.AT_OPENINGS, "length"
    head: Bytes[3002] = slice(proof, 0, 3002)
    alpha, z, gammas, betas, pos = staticcall Replay(PARTS[0]).replay(head, words)
    offs: uint256[135] = staticcall Merkle(PARTS[1]).check(proof, pos)
    rows: uint256[234] = staticcall Rows(PARTS[2]).rows(slice(proof, offs[130], 11032), slice(proof, offs[131], 6040), offs, gammas)
    es: uint256[78] = empty(uint256[78])
    tz: uint256[153] = empty(uint256[153])
    tgz: uint256[153] = empty(uint256[153])
    es, tz, tgz = staticcall Deep(PARTS[3]).deep(head, pos, z, gammas, rows)
    layers: Bytes[16248] = concat(slice(proof, offs[132], 5416), slice(proof, offs[133], 5416), slice(proof, offs[134], 5416))
    assert staticcall Fri(PARTS[4]).fri(slice(proof, C.AT_LAST, 200), layers, offs, pos, es, betas), "fri"
    # The composition identity at z.
    per: uint256[42] = staticcall Periodic(PARTS[5]).periodic(z)
    acc: uint256[3] = empty(uint256[3])
    pw: uint256[3] = empty(uint256[3])
    acc, pw = staticcall Transitions(PARTS[8]).transitions(staticcall Lane(PARTS[6]).lane(tz, tgz, per), staticcall Lane(PARTS[7]).lane(tz, tgz, per), per, tz, tgz, alpha)
    sets: uint256[126] = empty(uint256[126])
    for k: uint256 in range(4):
        sets, pw = staticcall Part(PARTS[9 + k]).part(tz, tgz, words, alpha, pw, sets)
    hz: uint256[3] = staticcall Rest(PARTS[15]).rest(z, tz, acc, sets, pw, staticcall Inverses(PARTS[13]).inverses(z), staticcall Inverses(PARTS[14]).inverses(z))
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
