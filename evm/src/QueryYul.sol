// SPDX-License-Identifier: AGPL-3.0-or-later
// NONOS Operating System
pragma solidity 0.8.28;

import {Attest8Constants as K} from "./Attest8Constants.sol";

/// One query in one Yul block (stark8/src/stark/verify.rs, fri/verify.rs): the
/// trace and composition rows under their roots, the DEEP value at x, every
/// FRI layer's leaf under its root holding the running value, each radix-8
/// fold as three radix-2 levels, and the last layer's polynomial at the end.
///
/// `ctx` words: z (0-2), gz (3-5), a (6-8), b (9-11), trace root (12),
/// composition root (13), the last layer's calldata offset (14), and pointers
/// to γ (15), β (16), the FRI roots (17) and a 1 KiB scratch (18). `tabs`
/// words point at ω^(2^b), ω^(-2^b), s^(8^l) and s^(-8^l), 8 bytes an entry.
/// Every power of ω a query needs is a product of table entries, so a query
/// calls modexp once, to invert (x - z)(x - gz).
library QueryYul {
    function check(uint256 ctx, uint256 tabs, uint256 off, uint256 pos) internal view returns (bool ok) {
        (uint256 w, uint256 kc, uint256 ln, uint256 nf, uint256 nl) = (K.WIDTH, K.CHUNKS, K.LOG_L, K.FOLDS, K.LAST);
        uint256 ar = K.LOG_ARITY;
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
            // The product of table entries base + b over the set bits b of e.
            function pw(t, base, bits, e) -> r {
                r := 1
                for { let b := 0 } lt(b, bits) { b := add(b, 1) } {
                    if and(shr(b, e), 1) { r := mulmod(r, tab(t, add(base, b)), 0xFFFFFFFF00000001) }
                }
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
                for {} gt(depth, 0) {} {
                    let bits := a
                    if lt(depth, a) { bits := depth }
                    let g := shl(bits, 1)
                    let own := and(i, sub(g, 1))
                    calldatacopy(sc, o, shl(5, own))
                    mstore(add(sc, shl(5, own)), h)
                    calldatacopy(add(sc, shl(5, add(own, 1))), add(o, shl(5, own)), shl(5, sub(sub(g, 1), own)))
                    h := keccak256(sc, shl(5, g))
                    o := add(o, shl(5, sub(g, 1)))
                    i := shr(bits, i)
                    depth := sub(depth, bits)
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
            // One radix-2 level on the 2h values at v: (a, c) at y_k to
            // (a + c) + β y_k^{-1} (a - c), y_k^{-1} = xi · step^k.
            function level(v, h, b0, b1, b2, xi, step) {
                let p := 0xFFFFFFFF00000001
                for { let k := 0 } lt(k, h) { k := add(k, 1) } {
                    let a := add(v, mul(96, k))
                    let c := add(v, mul(96, add(k, h)))
                    let e0, e1, e2 := mul3(mulmod(b0, xi, p), mulmod(b1, xi, p), mulmod(b2, xi, p),
                        add(mload(a), sub(p, mload(c))), add(mload(add(a, 32)), sub(p, mload(add(c, 32)))),
                        add(mload(add(a, 64)), sub(p, mload(add(c, 64)))))
                    mstore(a, addmod(add(mload(a), mload(c)), e0, p))
                    mstore(add(a, 32), addmod(add(mload(add(a, 32)), mload(add(c, 32))), e1, p))
                    mstore(add(a, 64), addmod(add(mload(add(a, 64)), mload(add(c, 64))), e2, p))
                    xi := mulmod(xi, step, p)
                }
            }
            let buf := word(ctx, 18)
            let tl := shl(3, w)
            let rp := shl(5, plen(ln, ar))
            let comp := add(add(off, tl), rp)
            let cl := add(mul(24, kc), 24)
            calldatacopy(buf, off, tl)
            ok := eq(path(keccak256(buf, tl), pos, add(off, tl), ln, ar, buf), word(ctx, 12))
            calldatacopy(buf, comp, cl)
            ok := and(ok, eq(path(keccak256(buf, cl), pos, add(comp, cl), ln, ar, buf), word(ctx, 13)))
            // DEEP at x = s ω^pos.
            let x := mulmod(7, pw(word(tabs, 0), 0, ln, pos), P)
            let g := word(ctx, 15)
            let s0, s1, s2, r0, r1, r2
            for { let i := 0 } lt(i, w) { i := add(i, 1) } {
                let t := u64(add(off, shl(3, i)))
                s0 := add(s0, mul(t, word(g, mul(3, i))))
                s1 := add(s1, mul(t, word(g, add(mul(3, i), 1))))
                s2 := add(s2, mul(t, word(g, add(mul(3, i), 2))))
                r0 := add(r0, mul(t, word(g, mul(3, add(w, i)))))
                r1 := add(r1, mul(t, word(g, add(mul(3, add(w, i)), 1))))
                r2 := add(r2, mul(t, word(g, add(mul(3, add(w, i)), 2))))
            }
            for { let j := 0 } lt(j, kc) { j := add(j, 1) } {
                let o := add(comp, mul(24, j))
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
            let v0, v1, v2 := mul3(add(a0, b0), add(a1, b1), add(a2, b2), i0, i1, i2)
            let m := add(comp, mul(24, kc))
            v0 := addmod(v0, u64(m), P) v1 := addmod(v1, u64(add(m, 8)), P) v2 := addmod(v2, u64(add(m, 16)), P)
            // FRI, layer by layer.
            let fo := add(comp, add(cl, rp))
            let idx := pos
            let lg := ln
            for { let l := 0 } lt(l, nf) { l := add(l, 1) } {
                let i := and(idx, sub(shl(sub(lg, 3), 1), 1))
                let at := add(fo, mul(24, shr(sub(lg, 3), idx)))
                calldatacopy(buf, fo, 192)
                ok := and(ok, eq(path(keccak256(buf, 192), i, add(fo, 192), sub(lg, 3), ar, buf), word(word(ctx, 17), l)))
                ok := and(ok, and(eq(u64(at), v0), and(eq(u64(add(at, 8)), v1), eq(u64(add(at, 16)), v2))))
                for { let k := 0 } lt(k, 24) { k := add(k, 1) } { mstore(add(buf, shl(5, k)), u64(add(fo, shl(3, k)))) }
                let xi := mulmod(tab(word(tabs, 3), l), pw(word(tabs, 1), mul(3, l), sub(lg, 3), i), P)
                let be := word(ctx, 16)
                let c0 := word(be, mul(3, l))
                let c1 := word(be, add(mul(3, l), 1))
                let c2 := word(be, add(mul(3, l), 2))
                level(buf, 4, c0, c1, c2, xi, 0xffffffff00)
                c0, c1, c2 := mul3(c0, c1, c2, c0, c1, c2)
                xi := mulmod(xi, xi, P)
                level(buf, 2, c0, c1, c2, xi, 0xfffeffff00000001)
                c0, c1, c2 := mul3(c0, c1, c2, c0, c1, c2)
                xi := mulmod(xi, xi, P)
                level(buf, 1, c0, c1, c2, xi, 1)
                let inv8 := 0xdfffffff20000001
                v0 := mulmod(mload(buf), inv8, P) v1 := mulmod(mload(add(buf, 32)), inv8, P) v2 := mulmod(mload(add(buf, 64)), inv8, P)
                fo := add(fo, add(192, shl(5, plen(sub(lg, 3), ar))))
                idx := i
                lg := sub(lg, 3)
            }
            let y := mulmod(tab(word(tabs, 2), nf), pw(word(tabs, 0), mul(3, nf), lg, idx), P)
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
