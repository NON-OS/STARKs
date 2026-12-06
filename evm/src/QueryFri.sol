// SPDX-License-Identifier: AGPL-3.0-or-later
// NONOS Operating System
pragma solidity 0.8.28;

import {Attest8Constants as K} from "./Attest8Constants.sol";

/// A query's walk through FRI (stark8/src/fri/verify.rs), in one Yul block:
/// layer l's leaf (its salt, then eight values) under its root holds the
/// running value at its slot, each radix-8 fold runs as seven butterflies,
/// and the last fold must equal the polynomial sent in the clear. `ctx` and
/// `tabs` are QueryRows's.
library QueryFri {
    function walk(uint256 ctx, uint256 tabs, uint256 fo, uint256 pos, uint256 v0, uint256 v1, uint256 v2)
        internal view returns (bool ok)
    {
        (uint256 ln, uint256 nf, uint256 nl, uint256 ar) = (K.LOG_L, K.FOLDS, K.LAST, K.LOG_ARITY);
        assembly ("memory-safe") {
            let P := 0xFFFFFFFF00000001
            function word(c, i) -> v { v := mload(add(c, shl(5, i))) }
            function u64(o) -> v { v := shr(192, calldataload(o)) }
            function tab(t, i) -> v { v := shr(192, mload(add(t, shl(3, i)))) }
            function mul3(a0, a1, a2, b0, b1, b2) -> c0, c1, c2 {
                let p := 0xFFFFFFFF00000001
                c0 := mod(add(mul(a0, b0), shl(1, add(mul(a1, b2), mul(a2, b1)))), p)
                c1 := mod(add(add(mul(a0, b1), mul(a1, b0)), shl(1, mul(a2, b2))), p)
                c2 := mod(add(add(mul(a0, b2), mul(a1, b1)), mul(a2, b0)), p)
            }
            // b^e by the modexp precompile: cheaper than a square-and-multiply
            // loop for any exponent past a few bits.
            function pmod(b, e) -> r {
                let m := mload(0x40)
                mstore(m, 32) mstore(add(m, 32), 32) mstore(add(m, 64), 32)
                mstore(add(m, 96), b) mstore(add(m, 128), e) mstore(add(m, 160), 0xFFFFFFFF00000001)
                if iszero(staticcall(gas(), 5, m, 192, m, 32)) { revert(0, 0) }
                r := mload(m)
            }
            // The digests a path holds at depth d: d binary, or three a full
            // four-ary level and one for an odd top bit.
            function plen(d, a) -> r {
                r := d
                if eq(a, 2) { r := add(mul(shr(1, d), 3), and(d, 1)) }
            }
            // Up the tree from h at index i, siblings at calldata o, 2^a
            // children a node (the top level takes what is left), hashing
            // each group in the scratch at sc.
            function path(h, i, o, depth, a, sc) -> r {
                // Four-ary levels while two bits remain: the running hash goes in
                // its slot, the three siblings around it, by a switch.
                if eq(a, 2) {
                    for {} gt(depth, 1) {} {
                        let s0 := calldataload(o)
                        let s1 := calldataload(add(o, 32))
                        let s2 := calldataload(add(o, 64))
                        switch and(i, 3)
                        case 0 { mstore(sc, h) mstore(add(sc, 32), s0) mstore(add(sc, 64), s1) mstore(add(sc, 96), s2) }
                        case 1 { mstore(sc, s0) mstore(add(sc, 32), h) mstore(add(sc, 64), s1) mstore(add(sc, 96), s2) }
                        case 2 { mstore(sc, s0) mstore(add(sc, 32), s1) mstore(add(sc, 64), h) mstore(add(sc, 96), s2) }
                        default { mstore(sc, s0) mstore(add(sc, 32), s1) mstore(add(sc, 64), s2) mstore(add(sc, 96), h) }
                        h := keccak256(sc, 128)
                        o := add(o, 96)
                        i := shr(2, i)
                        depth := sub(depth, 2)
                    }
                }
                // Binary levels: every level of a binary tree, or a four-ary
                // tree's odd top bit.
                for {} gt(depth, 0) {} {
                    let b := shl(5, and(i, 1))
                    mstore(add(sc, b), h)
                    mstore(add(sc, xor(b, 32)), calldataload(o))
                    h := keccak256(sc, 64)
                    o := add(o, 32)
                    i := shr(1, i)
                    depth := sub(depth, 1)
                }
                r := h
            }
            // One radix-2 butterfly: (a, c) at y to (a + c) + β y^{-1} (a - c),
            // written to out. pairc reads a and c from calldata (three
            // big-endian u64 each), pairm from memory (three words each).
            function bfly(a0, a1, a2, c0, c1, c2, out, b0, b1, b2, yi) {
                let p := 0xFFFFFFFF00000001
                let e0, e1, e2 := mul3(mulmod(b0, yi, p), mulmod(b1, yi, p), mulmod(b2, yi, p),
                    add(a0, sub(p, c0)), add(a1, sub(p, c1)), add(a2, sub(p, c2)))
                mstore(out, addmod(add(a0, c0), e0, p))
                mstore(add(out, 32), addmod(add(a1, c1), e1, p))
                mstore(add(out, 64), addmod(add(a2, c2), e2, p))
            }
            function pairc(oa, oc, out, b0, b1, b2, yi) {
                bfly(u64(oa), u64(add(oa, 8)), u64(add(oa, 16)), u64(oc), u64(add(oc, 8)), u64(add(oc, 16)), out, b0, b1, b2, yi)
            }
            function pairm(qa, qc, out, b0, b1, b2, yi) {
                bfly(mload(qa), mload(add(qa, 32)), mload(add(qa, 64)), mload(qc), mload(add(qc, 32)), mload(add(qc, 64)), out, b0, b1, b2, yi)
            }
            // The radix-8 fold of the leaf at calldata lo, x^{-1} = xi: pairs
            // (k, k + 4) at x ζ^k, then (k, k + 2) at x² ζ^{2k}, then (0, 1) at
            // x^4, β squaring each level; 8 Σ_j β^j f_j, divided by 8 at the end.
            function fold(lo, sc, xi, b0, b1, b2) -> r0, r1, r2 {
                let p := 0xFFFFFFFF00000001
                pairc(lo, add(lo, 96), sc, b0, b1, b2, xi)
                let y := mulmod(xi, 0xffffffff00, p)
                pairc(add(lo, 24), add(lo, 120), add(sc, 96), b0, b1, b2, y)
                y := mulmod(y, 0xffffffff00, p)
                pairc(add(lo, 48), add(lo, 144), add(sc, 192), b0, b1, b2, y)
                y := mulmod(y, 0xffffffff00, p)
                pairc(add(lo, 72), add(lo, 168), add(sc, 288), b0, b1, b2, y)
                b0, b1, b2 := mul3(b0, b1, b2, b0, b1, b2)
                xi := mulmod(xi, xi, p)
                pairm(sc, add(sc, 192), sc, b0, b1, b2, xi)
                pairm(add(sc, 96), add(sc, 288), add(sc, 96), b0, b1, b2, mulmod(xi, 0xfffeffff00000001, p))
                b0, b1, b2 := mul3(b0, b1, b2, b0, b1, b2)
                pairm(sc, add(sc, 96), sc, b0, b1, b2, mulmod(xi, xi, p))
                r0 := mulmod(mload(sc), 0xdfffffff20000001, p)
                r1 := mulmod(mload(add(sc, 32)), 0xdfffffff20000001, p)
                r2 := mulmod(mload(add(sc, 64)), 0xdfffffff20000001, p)
            }
            let buf := word(ctx, 18)
            ok := 1
            let idx := pos
            let lg := ln
            for { let l := 0 } lt(l, nf) { l := add(l, 1) } {
                let i := and(idx, sub(shl(sub(lg, 3), 1), 1))
                let at := add(add(fo, 16), mul(24, shr(sub(lg, 3), idx)))
                calldatacopy(buf, fo, 208)
                ok := and(ok, eq(path(keccak256(buf, 208), i, add(fo, 208), sub(lg, 3), ar, buf), word(word(ctx, 17), l)))
                ok := and(ok, and(eq(u64(at), v0), and(eq(u64(add(at, 8)), v1), eq(u64(add(at, 16)), v2))))
                let be := word(ctx, 16)
                v0, v1, v2 := fold(add(fo, 16), buf, mulmod(tab(word(tabs, 3), l), pmod(tab(word(tabs, 1), 0), shl(mul(3, l), i)), P),
                    word(be, mul(3, l)), word(be, add(mul(3, l), 1)), word(be, add(mul(3, l), 2)))
                fo := add(fo, add(208, shl(5, plen(sub(lg, 3), ar))))
                idx := i
                lg := sub(lg, 3)
            }
            let y := mulmod(tab(word(tabs, 2), nf), pmod(tab(word(tabs, 0), 0), shl(mul(3, nf), idx)), P)
            let last := word(ctx, 14)
            let h0, h1, h2
            for { let j := nl } gt(j, 0) { j := sub(j, 1) } {
                let o := add(last, mul(24, sub(j, 1)))
                h0 := addmod(mulmod(h0, y, P), u64(o), P)
                h1 := addmod(mulmod(h1, y, P), u64(add(o, 8)), P)
                h2 := addmod(mulmod(h2, y, P), u64(add(o, 16)), P)
            }
            ok := and(ok, and(eq(h0, v0), and(eq(h1, v1), eq(h2, v2))))
        }
    }
}
