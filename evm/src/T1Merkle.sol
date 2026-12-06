// SPDX-License-Identifier: AGPL-3.0-or-later
// NONOS Operating System
pragma solidity 0.8.28;

/// The T1 verifier's multiproofs in Yul, a measurement beside
/// evm/vyper/t1_merkle.vy: the same five trees, the same canonical walk
/// (stark8/src/multiproof), the same output (each query's leaf offset per
/// tree, then each tree's first leaf), read from calldata without a copy.
contract T1Merkle {
    function check(bytes calldata proof, uint256[26] calldata pos) external pure returns (uint256[135] memory out) {
        assembly ("memory-safe") {
            let cut := shl(56, sub(shl(200, 1), 1))
            let idxm := sub(shl(56, 1), 1)
            let base := proof.offset
            let plen := proof.length
            let known := mload(0x40)
            let keys := add(known, 0x400)
            let leaf := add(keys, 0x400)
            mstore(0x40, add(leaf, 0x200))
            let at := 3002
            for { let t := 0 } lt(t, 5) { t := add(t, 1) } {
                // Depths 18, 18, 15, 12, 9; leaf widths 424, 232, 208; roots in the head.
                let d := 18
                let w := 208
                let r := add(2703, mul(25, sub(t, 2)))
                switch t
                case 0 { w := 424 r := 5 }
                case 1 { w := 232 r := 30 }
                default { d := sub(21, mul(3, t)) }
                mstore(add(out, shl(5, add(130, t))), at)
                // Keys (index << 5 | query), sorted by insertion.
                for { let k := 0 } lt(k, 26) { k := add(k, 1) } {
                    let v := or(shl(5, and(calldataload(add(pos, shl(5, k))), sub(shl(d, 1), 1))), k)
                    let j := k
                    for {} and(gt(j, 0), gt(mload(add(keys, shl(5, sub(j, 1)))), v)) { j := sub(j, 1) } {
                        mstore(add(keys, shl(5, j)), mload(add(keys, shl(5, sub(j, 1)))))
                    }
                    mstore(add(keys, shl(5, j)), v)
                }
                // The distinct leaves, hashed from their wire bytes.
                let n := 0
                let prev := not(0)
                for { let k := 0 } lt(k, 26) { k := add(k, 1) } {
                    let key := mload(add(keys, shl(5, k)))
                    let v := shr(5, key)
                    if iszero(eq(v, prev)) {
                        let o := add(at, mul(w, n))
                        if gt(add(o, w), plen) { revert(0, 0) }
                        calldatacopy(leaf, add(base, o), w)
                        mstore(add(known, shl(5, n)), or(and(keccak256(leaf, w), cut), v))
                        n := add(n, 1)
                        prev := v
                    }
                    mstore(add(out, shl(5, add(mul(26, t), and(key, 31)))), add(at, mul(w, sub(n, 1))))
                }
                at := add(at, mul(w, n))
                mstore(add(known, shl(5, n)), not(0))
                // The multiproof, level by level, in place.
                for { let l := 0 } lt(l, d) { l := add(l, 1) } {
                    let k := 0
                    let m := 0
                    for {} lt(k, n) {} {
                        let e := mload(add(known, shl(5, k)))
                        let i := and(e, idxm)
                        let nxt := mload(add(known, shl(5, add(k, 1))))
                        let sib := 0
                        switch and(lt(add(k, 1), n), eq(and(nxt, idxm), xor(i, 1)))
                        case 1 { sib := and(nxt, cut) k := add(k, 2) }
                        default {
                            if gt(add(at, 25), plen) { revert(0, 0) }
                            sib := and(calldataload(add(base, at)), cut)
                            at := add(at, 25)
                            k := add(k, 1)
                        }
                        switch and(i, 1)
                        case 0 { mstore(0, and(e, cut)) mstore(32, sib) }
                        default { mstore(0, sib) mstore(32, and(e, cut)) }
                        mstore(add(known, shl(5, m)), or(and(keccak256(0, 64), cut), shr(1, i)))
                        m := add(m, 1)
                    }
                    n := m
                    mstore(add(known, shl(5, n)), not(0))
                }
                if or(iszero(eq(n, 1)), iszero(eq(mload(known), and(calldataload(add(base, r)), cut)))) {
                    revert(0, 0)
                }
            }
            if iszero(eq(at, plen)) { revert(0, 0) }
        }
    }
}
