// SPDX-License-Identifier: AGPL-3.0-or-later
// NONOS Operating System
pragma solidity 0.8.28;

import {Field} from "./Field.sol";

/// One radix-8 FRI fold (stark8/src/fri/fold.rs), as three radix-2 levels:
/// values v_k = f(x ζ^k) pair as (k, k + 4) since ζ^4 = -1, and each level sets
/// (a, b) at y to (a + b) + β y^{-1} (a - b), squaring β and y. Three levels
/// give 8 Σ_j β^j f_j(x^8), so the result is divided by 8 once.
library Fold {
    uint256 internal constant P = 0xFFFFFFFF00000001;
    /// ζ^{-k} for k = 1, 2, 3, ζ a primitive 8th root of unity.
    uint256 internal constant ZI1 = 0xffffffff00;
    uint256 internal constant ZI2 = 0xfffeffff00000001;
    uint256 internal constant ZI3 = 0x1000000;
    uint256 internal constant INV8 = 0xdfffffff20000001;

    /// The eight values at `off` in calldata, 24 bytes each, into `v`.
    function load(uint256 v, uint256 off) internal pure {
        assembly ("memory-safe") {
            for { let k := 0 } lt(k, 24) { k := add(k, 1) } {
                mstore(add(v, shl(5, k)), shr(192, calldataload(add(off, shl(3, k)))))
            }
        }
    }

    /// One level: pairs (k, k + h) for k < h, at y_k^{-1} = xi · zinv[k].
    function level(uint256 v, uint256 h, uint256 b0, uint256 b1, uint256 b2, uint256[4] memory yi) internal pure {
        for (uint256 k = 0; k < h; k++) {
            uint256 a = v + 96 * k;
            uint256 c = v + 96 * (k + h);
            uint256 s0;
            uint256 s1;
            uint256 s2;
            uint256 d0;
            uint256 d1;
            uint256 d2;
            assembly ("memory-safe") {
                s0 := addmod(mload(a), mload(c), P)
                s1 := addmod(mload(add(a, 32)), mload(add(c, 32)), P)
                s2 := addmod(mload(add(a, 64)), mload(add(c, 64)), P)
                d0 := addmod(mload(a), sub(P, mload(c)), P)
                d1 := addmod(mload(add(a, 32)), sub(P, mload(add(c, 32))), P)
                d2 := addmod(mload(add(a, 64)), sub(P, mload(add(c, 64))), P)
            }
            (uint256 e0, uint256 e1, uint256 e2) = Field.scale3(b0, b1, b2, yi[k]);
            (d0, d1, d2) = Field.mul3(e0, e1, e2, d0, d1, d2);
            assembly ("memory-safe") {
                mstore(a, addmod(s0, d0, P))
                mstore(add(a, 32), addmod(s1, d1, P))
                mstore(add(a, 64), addmod(s2, d2, P))
            }
        }
    }

    /// The fold of the leaf at `off` whose first point is x, given x^{-1}.
    function fold(uint256 v, uint256 off, uint256 xi, uint256 b0, uint256 b1, uint256 b2)
        internal pure returns (uint256, uint256, uint256)
    {
        load(v, off);
        level(v, 4, b0, b1, b2, [xi, mulmod(xi, ZI1, P), mulmod(xi, ZI2, P), mulmod(xi, ZI3, P)]);
        (b0, b1, b2) = Field.mul3(b0, b1, b2, b0, b1, b2);
        xi = mulmod(xi, xi, P);
        level(v, 2, b0, b1, b2, [xi, mulmod(xi, ZI2, P), 0, 0]);
        (b0, b1, b2) = Field.mul3(b0, b1, b2, b0, b1, b2);
        xi = mulmod(xi, xi, P);
        level(v, 1, b0, b1, b2, [xi, 0, 0, 0]);
        uint256 r0;
        uint256 r1;
        uint256 r2;
        assembly ("memory-safe") {
            r0 := mload(v)
            r1 := mload(add(v, 32))
            r2 := mload(add(v, 64))
        }
        return Field.scale3(r0, r1, r2, INV8);
    }
}
