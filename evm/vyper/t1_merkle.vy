# pragma version 0.4.3
# SPDX-License-Identifier: AGPL-3.0-or-later
# NONOS Operating System
"""
@title The T1 transfer verifier's Merkle multiproofs
@notice Checks a compact proof's trees (trace, composition, each FRI
        layer) against their roots in the head (stark8/src/multiproof):
        per tree, each distinct opened leaf once, ascending, then the
        multiproof, walked level by level with the known indices ascending;
        where an index's sibling is not itself known, the next digest is that
        sibling. A leaf's digest is Keccak-256 of its wire bytes (salt, then
        values, big-endian), a node's of its two children's 32-byte digests,
        each cut to 25 bytes. Refuses a wrong root, a short proof, and bytes
        left over. Returns, per tree and query, the offset of the query's leaf,
        then each tree's first leaf's offset.
"""

import t1_consts as C
import t1_sort as S

MAX_PROOF: constant(uint256) = 70000
# The top 25 bytes of a word: a digest cut to 25 bytes.
CUT: constant(uint256) = ((1 << 200) - 1) << 56
IDX: constant(uint256) = (1 << 56) - 1
Q: constant(uint256) = C.QUERIES
TREES: constant(uint256) = 2 + C.FOLDS
OUT: constant(uint256) = Q * TREES + TREES


@external
@view
def check(proof: Bytes[MAX_PROOF], pos: uint256[Q]) -> uint256[OUT]:
    at: uint256 = C.AT_OPENINGS
    plen: uint256 = len(proof)
    # Bound: offsets below 2^17 and counts below 2^5, so no unchecked sum or
    # product here overflows.
    out: uint256[OUT] = empty(uint256[OUT])
    for t: uint256 in range(TREES):
        # Trace and composition at depth log_l; FRI layer l at log_l - 3 (l + 1).
        d: uint256 = C.LOG_L
        w: uint256 = 16 + 8 * C.WIDTH
        r: uint256 = C.AT_ROOTS
        if t == 1:
            w = 16 + 24 * C.CHUNKS + 24
            r = C.AT_ROOTS + C.DIG
        elif t >= 2:
            d = unsafe_sub(C.LOG_L, unsafe_mul(3, unsafe_sub(t, 1)))
            w = 208
            r = unsafe_add(C.AT_FRI_ROOTS, unsafe_mul(C.DIG, unsafe_sub(t, 2)))
        # Each query's index with the query below it, sorted: the distinct
        # indices ascending, and each query's rank among them.
        keys: uint256[Q] = empty(uint256[Q])
        for k: uint256 in range(Q):
            keys[k] = ((pos[k] & ((1 << d) - 1)) << 5) | k
        keys = S.sort26(keys)
        out[unsafe_add(Q * TREES, t)] = at
        # Known entries: a 25-byte digest in the top 200 bits, its index in
        # the low 56.
        known: uint256[Q + 1] = empty(uint256[Q + 1])
        n: uint256 = 0
        prev: uint256 = max_value(uint256)
        for k: uint256 in range(Q):
            v: uint256 = keys[k] >> 5
            if v != prev:
                known[n] = (convert(keccak256(slice(proof, unsafe_add(at, unsafe_mul(w, n)), w)), uint256) & CUT) | v
                n = unsafe_add(n, 1)
                prev = v
            out[unsafe_add(unsafe_mul(Q, t), keys[k] & 31)] = unsafe_add(at, unsafe_mul(w, unsafe_sub(n, 1)))
        at = unsafe_add(at, unsafe_mul(w, n))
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
                k1: uint256 = unsafe_add(k, 1)
                nxt: uint256 = known[k1]
                sib: uint256 = 0
                if k1 < n and nxt & IDX == i ^ 1:
                    sib = nxt & CUT
                    k = unsafe_add(k, 2)
                else:
                    # A 25-byte digest; extract32 reads past it but for the last.
                    if unsafe_add(at, 32) <= plen:
                        sib = convert(extract32(proof, at), uint256) & CUT
                    else:
                        sib = convert(convert(slice(proof, at, C.DIG), bytes25), uint256) << 56
                    at = unsafe_add(at, C.DIG)
                    k = k1
                h: uint256 = e & CUT
                if i & 1 == 0:
                    known[m] = (convert(keccak256(abi_encode(h, sib)), uint256) & CUT) | (i >> 1)
                else:
                    known[m] = (convert(keccak256(abi_encode(sib, h)), uint256) & CUT) | (i >> 1)
                m = unsafe_add(m, 1)
            n = m
        root: uint256 = convert(convert(slice(proof, r, C.DIG), bytes25), uint256) << 56
        assert n == 1 and known[0] == root, "root"
    assert at == len(proof), "length"
    return out
