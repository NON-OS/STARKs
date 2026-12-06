// SPDX-License-Identifier: AGPL-3.0-or-later
// NONOS Operating System
pragma solidity 0.8.28;

import {Attest8Constants as K} from "./Attest8Constants.sol";

/// A query's rows and its DEEP value (stark8/src/stark/verify.rs), in one Yul
/// block: the trace and composition rows under their roots, and
///
///   D(x) = (Σ γ_i t_i + Σ γ''_j H'_j - a)/(x - z) + (Σ γ'_i t_i - b)/(x - gz) + G(x)
///
/// at x = s ω^pos, one inversion serving both denominators.
///
/// `ctx` words: z (0-2), gz (3-5), a (6-8), b (9-11), trace root (12),
/// composition root (13), the last layer's calldata offset (14), and pointers
/// to γ (15), β (16), the FRI roots (17) and a 1 KiB scratch (18). `tabs`
/// words point at ω^(2^b), ω^(-2^b), s^(8^l) and s^(-8^l), 8 bytes an entry.
library QueryRows {
    function deep(uint256 ctx, uint256 tabs, uint256 off, uint256 pos)
        internal view returns (bool ok, uint256 v0, uint256 v1, uint256 v2)
    {
        (uint256 w, uint256 kc, uint256 ln, uint256 ar) = (K.WIDTH, K.CHUNKS, K.LOG_L, K.LOG_ARITY);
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
            function inv(x) -> r {
                let m := mload(0x40)
                mstore(m, 32) mstore(add(m, 32), 32) mstore(add(m, 64), 32)
                mstore(add(m, 96), x) mstore(add(m, 128), 0xFFFFFFFEFFFFFFFF) mstore(add(m, 160), 0xFFFFFFFF00000001)
                if iszero(staticcall(gas(), 5, m, 192, m, 32)) { revert(0, 0) }
                r := mload(m)
            }
            function inv3(a0, a1, a2) -> c0, c1, c2 {
                let p := 0xFFFFFFFF00000001
                let d0 := addmod(mulmod(a0, a0, p), sub(p, mulmod(shl(1, a1), a2, p)), p)
                let d1 := addmod(mulmod(shl(1, a2), a2, p), sub(p, mulmod(a0, a1, p)), p)
                let d2 := addmod(mulmod(a1, a1, p), sub(p, mulmod(a0, a2, p)), p)
                let n := inv(addmod(mulmod(a0, d0, p), mulmod(2, addmod(mulmod(a2, d1, p), mulmod(a1, d2, p), p), p), p))
                c0 := mulmod(d0, n, p) c1 := mulmod(d1, n, p) c2 := mulmod(d2, n, p)
            }
            let buf := word(ctx, 18)
            let tl := shl(3, w)
            let rp := shl(5, plen(ln, ar))
            let comp := add(add(off, add(16, tl)), rp)
            let cl := add(mul(24, kc), 24)
            calldatacopy(buf, off, add(16, tl))
            ok := eq(path(keccak256(buf, add(16, tl)), pos, add(off, add(16, tl)), ln, ar, buf), word(ctx, 12))
            calldatacopy(buf, comp, add(16, cl))
            ok := and(ok, eq(path(keccak256(buf, add(16, cl)), pos, add(comp, add(16, cl)), ln, ar, buf), word(ctx, 13)))
            // DEEP at x = s ω^pos.
            let x := mulmod(7, pmod(tab(word(tabs, 0), 0), pos), P)
            let g := word(ctx, 15)
            let s0, s1, s2, r0, r1, r2
            // Σ γ_i t_i and Σ γ'_i t_i, stepping pointers into γ (three words an
            // element) and the row; each product is below 2^128, so the sums
            // stay unreduced.
            {
                let gp := g
                let gq := add(g, mul(96, w))
                let end := add(add(off, 16), shl(3, w))
                for { let o := add(off, 16) } lt(o, end) { o := add(o, 8) } {
                    let t := u64(o)
                    s0 := add(s0, mul(t, mload(gp)))
                    s1 := add(s1, mul(t, mload(add(gp, 32))))
                    s2 := add(s2, mul(t, mload(add(gp, 64))))
                    r0 := add(r0, mul(t, mload(gq)))
                    r1 := add(r1, mul(t, mload(add(gq, 32))))
                    r2 := add(r2, mul(t, mload(add(gq, 64))))
                    gp := add(gp, 96)
                    gq := add(gq, 96)
                }
            }
            for { let j := 0 } lt(j, kc) { j := add(j, 1) } {
                let o := add(add(comp, 16), mul(24, j))
                let k := mul(3, add(shl(1, w), j))
                let e0, e1, e2 := mul3(word(g, k), word(g, add(k, 1)), word(g, add(k, 2)), u64(o), u64(add(o, 8)), u64(add(o, 16)))
                s0 := add(s0, e0) s1 := add(s1, e1) s2 := add(s2, e2)
            }
            s0 := addmod(s0, sub(P, word(ctx, 6)), P) s1 := addmod(s1, sub(P, word(ctx, 7)), P) s2 := addmod(s2, sub(P, word(ctx, 8)), P)
            r0 := addmod(r0, sub(P, word(ctx, 9)), P) r1 := addmod(r1, sub(P, word(ctx, 10)), P) r2 := addmod(r2, sub(P, word(ctx, 11)), P)
            let d0 := addmod(x, sub(P, word(ctx, 0)), P)
            let d1 := sub(P, word(ctx, 1))
            let d2 := sub(P, word(ctx, 2))
            let f0 := addmod(x, sub(P, word(ctx, 3)), P)
            let f1 := sub(P, word(ctx, 4))
            let f2 := sub(P, word(ctx, 5))
            let i0, i1, i2 := mul3(d0, d1, d2, f0, f1, f2)
            i0, i1, i2 := inv3(i0, i1, i2)
            let a0, a1, a2 := mul3(s0, s1, s2, f0, f1, f2)
            let b0, b1, b2 := mul3(r0, r1, r2, d0, d1, d2)
            v0, v1, v2 := mul3(add(a0, b0), add(a1, b1), add(a2, b2), i0, i1, i2)
            let m := add(add(comp, 16), mul(24, kc))
            v0 := addmod(v0, u64(m), P) v1 := addmod(v1, u64(add(m, 8)), P) v2 := addmod(v2, u64(add(m, 16)), P)
        }
    }
}
