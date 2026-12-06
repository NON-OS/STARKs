# pragma version 0.4.3
# SPDX-License-Identifier: AGPL-3.0-or-later
# NONOS Operating System
"""
@title The T1 transfer verifier's transcript
@notice Replays a compact proof's Keccak transcript (stark8/src/transcript.rs)
        from its head: the statement, the roots and claims as their wire
        bytes, the grinds checked. Absorbing sets s = H(s || 0 || data);
        a draw after an absorb squeezes H(s || 1 || BE64(i)); a nonce of g
        bits needs H(s || 2 || BE64(n)) to start with g zero bits and is then
        absorbed. A 25-byte root is absorbed as its 32-byte digest, the last
        seven bytes zero. Refuses words at or above p and amounts at or above
        2^61, as TransferAir::new does.
"""

import f3
import t1_consts as C

P: constant(uint256) = 18446744069414584321
LIMIT: constant(uint256) = 2305843009213693952
MAX_PROOF: constant(uint256) = 70000
# A 25-byte root is absorbed as its 32-byte digest: these seven bytes follow.
PAD: constant(Bytes[7]) = b"\x00\x00\x00\x00\x00\x00\x00"


@internal
@pure
def squeeze(s: bytes32, i: uint256) -> bytes32:
    return keccak256(concat(s, b"\x01", convert(convert(i, uint64), bytes8)))


@internal
@pure
def draw3(s: bytes32, i0: uint256) -> (uint256[3], uint256):
    """The first three words of a squeezed block, all below p, or the next."""
    i: uint256 = i0
    for _: uint256 in range(16):
        b: uint256 = convert(self.squeeze(s, i), uint256)
        i += 1
        x: uint256[3] = [b >> 192, (b >> 128) & 18446744073709551615, (b >> 64) & 18446744073709551615]
        if x[0] < P and x[1] < P and x[2] < P:
            return x, i
    raise "draw"


@internal
@pure
def grind(s: bytes32, nonce: Bytes[8], bits: uint256) -> bytes32:
    h: uint256 = convert(keccak256(concat(s, b"\x02", nonce)), uint256)
    assert h >> (256 - bits) == 0, "grind"
    return keccak256(concat(s, b"\x00", nonce))


@internal
@pure
def pow2k(x: uint256[3], k: uint256) -> uint256[3]:
    y: uint256[3] = x
    for _: uint256 in range(32):
        if _ == k:
            break
        y[0], y[1], y[2] = f3.mul3(y[0], y[1], y[2], y[0], y[1], y[2])
    return y


@internal
@pure
def statement(words: uint256[66]) -> Bytes[544]:
    for i: uint256 in range(66):
        assert words[i] < P, "words"
    for i: uint256 in range(44, 48):
        assert words[i] < LIMIT, "amount"
    c: uint256[17] = empty(uint256[17])
    for i: uint256 in range(66):
        c[i // 4] |= words[i] << (192 - 64 * (i % 4))
    b: bytes32[17] = empty(bytes32[17])
    for i: uint256 in range(17):
        b[i] = convert(c[i], bytes32)
    return concat(b"NONOS-TRANSFER-8", b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7], b[8], b[9],
                  b[10], b[11], b[12], b[13], b[14], b[15], slice(b[16], 0, 16))


@external
@view
def replay(proof: Bytes[MAX_PROOF], words: uint256[66]) -> (uint256[3], uint256[3], uint256[330], uint256[9], uint256[26]):
    """alpha, z, the gammas, the betas and layer 0's query positions."""
    assert len(proof) > C.AT_OPENINGS and slice(proof, 0, 5) == b"NOX8\x02", "header"
    s: bytes32 = keccak256(concat(C.PREFIX, b"\x00", self.statement(words)))
    s = keccak256(concat(s, b"\x00", C.PERIODIC_DIGEST))
    s = keccak256(concat(s, b"\x00", C.ROWSETS_DIGEST))
    s = keccak256(concat(s, b"\x00", concat(slice(proof, C.AT_ROOTS, C.DIG), PAD)))
    i: uint256 = 0
    alpha: uint256[3] = empty(uint256[3])
    alpha, i = self.draw3(s, 0)
    s = keccak256(concat(s, b"\x00", concat(slice(proof, C.AT_ROOTS + C.DIG, C.DIG), PAD)))
    z: uint256[3] = empty(uint256[3])
    i = 0
    for _: uint256 in range(16):
        z, i = self.draw3(s, i)
        n: uint256[3] = self.pow2k(z, 12)
        l: uint256[3] = self.pow2k([z[0] * C.SHIFT_INV % P, z[1] * C.SHIFT_INV % P, z[2] * C.SHIFT_INV % P], C.LOG_L)
        if (n[0] != 1 or n[1] != 0 or n[2] != 0) and (l[0] != 1 or l[1] != 0 or l[2] != 0):
            break
        assert _ < 15, "z"
    s = keccak256(concat(s, b"\x00", slice(proof, C.AT_TRACE_Z, 24 * C.WIDTH)))
    s = keccak256(concat(s, b"\x00", slice(proof, C.AT_TRACE_GZ, 24 * C.WIDTH)))
    s = keccak256(concat(s, b"\x00", slice(proof, C.AT_COMP_Z, 24 * C.CHUNKS)))
    s = self.grind(s, slice(proof, C.AT_DEEP_NONCE, 8), C.DEEP_GRIND)
    gammas: uint256[330] = empty(uint256[330])
    i = 0
    for k: uint256 in range(C.GAMMAS):
        g: uint256[3] = empty(uint256[3])
        g, i = self.draw3(s, i)
        gammas[3 * k] = g[0]
        gammas[3 * k + 1] = g[1]
        gammas[3 * k + 2] = g[2]
    betas: uint256[9] = empty(uint256[9])
    for l: uint256 in range(C.FOLDS):
        s = keccak256(concat(s, b"\x00", concat(slice(proof, C.AT_FRI_ROOTS + C.DIG * l, C.DIG), PAD)))
        s = self.grind(s, slice(proof, C.AT_COMMIT_NONCES + 8 * l, 8), C.COMMIT_GRIND)
        b: uint256[3] = empty(uint256[3])
        b, i = self.draw3(s, 0)
        betas[3 * l] = b[0]
        betas[3 * l + 1] = b[1]
        betas[3 * l + 2] = b[2]
    s = keccak256(concat(s, b"\x00", slice(proof, C.AT_LAST, 24 * C.LAST)))
    s = self.grind(s, slice(proof, C.AT_QUERY_NONCE, 8), C.QUERY_GRIND)
    pos: uint256[26] = empty(uint256[26])
    for k: uint256 in range(C.QUERIES):
        pos[k] = (convert(self.squeeze(s, k), uint256) >> 192) & ((1 << C.LOG_L) - 1)
    return alpha, z, gammas, betas, pos
