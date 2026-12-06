# pragma version 0.4.3
# SPDX-License-Identifier: AGPL-3.0-or-later
# NONOS Operating System
"""
@title The T1 transfer verifier's Merkle multiproofs
@notice Checks a compact proof's five trees (trace, composition, the three
        FRI layers) against their roots in the head (stark8/src/multiproof):
        per tree, each distinct opened leaf once, ascending, then the
        multiproof, walked level by level with the known indices ascending;
        where an index's sibling is not itself known, the next digest is that
        sibling. A leaf's digest is Keccak-256 of its wire bytes (salt, then
        values, big-endian), a node's of its two children's 32-byte digests,
        each cut to 25 bytes. Refuses a wrong root, a short proof, and bytes
        left over. Returns, per tree and query, the offset of the query's leaf.
"""

import t1_consts as C
import t1_sort as S

MAX_PROOF: constant(uint256) = 70000
# The top 25 bytes of a word: a digest cut to 25 bytes.
CUT: constant(uint256) = ((1 << 200) - 1) << 56
IDX: constant(uint256) = (1 << 56) - 1
TREES: constant(uint256) = 5
Q: constant(uint256) = 26


@external
@view
def check(proof: Bytes[MAX_PROOF], pos: uint256[Q]) -> uint256[130]:
    depths: uint256[TREES] = [C.LOG_L, C.LOG_L, C.LOG_L - 3, C.LOG_L - 6, C.LOG_L - 9]
    widths: uint256[TREES] = [16 + 8 * C.WIDTH, 16 + 24 * C.CHUNKS + 24, 208, 208, 208]
    roots: uint256[TREES] = [C.AT_ROOTS, C.AT_ROOTS + C.DIG, C.AT_FRI_ROOTS, C.AT_FRI_ROOTS + C.DIG, C.AT_FRI_ROOTS + 2 * C.DIG]
    at: uint256 = C.AT_OPENINGS
    out: uint256[130] = empty(uint256[130])
    for t: uint256 in range(TREES):
        d: uint256 = depths[t]
        w: uint256 = widths[t]
        # Each query's index with the query below it, sorted: the distinct
        # indices ascending, and each query's rank among them.
        keys: uint256[Q] = empty(uint256[Q])
        for k: uint256 in range(Q):
            keys[k] = ((pos[k] & ((1 << d) - 1)) << 5) | k
        keys = S.sort26(keys)
        # Known entries: a 25-byte digest in the top 200 bits, its index in
        # the low 56.
        known: uint256[Q] = empty(uint256[Q])
        n: uint256 = 0
        prev: uint256 = max_value(uint256)
        for k: uint256 in range(Q):
            v: uint256 = keys[k] >> 5
            if v != prev:
                known[n] = (convert(keccak256(slice(proof, at + w * n, w)), uint256) & CUT) | v
                n += 1
                prev = v
            out[Q * t + (keys[k] & 31)] = at + w * (n - 1)
        at += w * n
        # The multiproof, level by level, in place.
        for _: uint256 in range(C.LOG_L):
            if _ == d:
                break
            k: uint256 = 0
            m: uint256 = 0
            for __: uint256 in range(Q):
                if k >= n:
                    break
                e: uint256 = known[k]
                i: uint256 = e & IDX
                sib: uint256 = 0
                nxt: uint256 = 0
                if k + 1 < n:
                    nxt = known[k + 1]
                if k + 1 < n and nxt & IDX == i ^ 1:
                    sib = nxt & CUT
                    k += 2
                else:
                    # A 25-byte digest; extract32 reads past it but for the last.
                    if at + 32 <= len(proof):
                        sib = convert(extract32(proof, at), uint256) & CUT
                    else:
                        sib = convert(convert(slice(proof, at, C.DIG), bytes25), uint256) << 56
                    at += C.DIG
                    k += 1
                h: uint256 = e & CUT
                if i & 1 == 0:
                    known[m] = (convert(keccak256(abi_encode(h, sib)), uint256) & CUT) | (i >> 1)
                else:
                    known[m] = (convert(keccak256(abi_encode(sib, h)), uint256) & CUT) | (i >> 1)
                m += 1
            n = m
        r: uint256 = convert(convert(slice(proof, roots[t], C.DIG), bytes25), uint256) << 56
        assert n == 1 and known[0] == r, "root"
    assert at == len(proof), "length"
    return out
