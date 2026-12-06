// SPDX-License-Identifier: AGPL-3.0-or-later
// NONOS Operating System
pragma solidity 0.8.28;

/// Goldilocks and its cubic extension, as format 8 defines them
/// (stark8/src/fp.rs, fp3.rs): p = 2^64 - 2^32 + 1 and F_p^3 = F_p[X]/(X^3 - 2).
/// An F_p^3 element travels as three stack words, each below p, so no
/// arithmetic allocates memory. Products of two coordinates are below 2^128,
/// so a handful of them sum without overflow before one reduction.
library Field {
    uint256 internal constant P = 0xFFFFFFFF00000001;

    function add3(uint256 a0, uint256 a1, uint256 a2, uint256 b0, uint256 b1, uint256 b2)
        internal pure returns (uint256 c0, uint256 c1, uint256 c2)
    {
        assembly ("memory-safe") {
            c0 := addmod(a0, b0, P)
            c1 := addmod(a1, b1, P)
            c2 := addmod(a2, b2, P)
        }
    }

    function sub3(uint256 a0, uint256 a1, uint256 a2, uint256 b0, uint256 b1, uint256 b2)
        internal pure returns (uint256 c0, uint256 c1, uint256 c2)
    {
        assembly ("memory-safe") {
            c0 := addmod(a0, sub(P, b0), P)
            c1 := addmod(a1, sub(P, b1), P)
            c2 := addmod(a2, sub(P, b2), P)
        }
    }

    /// Schoolbook with X^3 = 2: the X^3 and X^4 terms fold back doubled.
    function mul3(uint256 a0, uint256 a1, uint256 a2, uint256 b0, uint256 b1, uint256 b2)
        internal pure returns (uint256 c0, uint256 c1, uint256 c2)
    {
        assembly ("memory-safe") {
            let x3 := add(mul(a1, b2), mul(a2, b1))
            c0 := mod(add(mul(a0, b0), shl(1, x3)), P)
            c1 := mod(add(add(mul(a0, b1), mul(a1, b0)), shl(1, mul(a2, b2))), P)
            c2 := mod(add(add(mul(a0, b2), mul(a1, b1)), mul(a2, b0)), P)
        }
    }

    function scale3(uint256 a0, uint256 a1, uint256 a2, uint256 s)
        internal pure returns (uint256 c0, uint256 c1, uint256 c2)
    {
        assembly ("memory-safe") {
            c0 := mulmod(a0, s, P)
            c1 := mulmod(a1, s, P)
            c2 := mulmod(a2, s, P)
        }
    }

    /// x^e by the modexp precompile.
    function pow(uint256 x, uint256 e) internal view returns (uint256 r) {
        assembly ("memory-safe") {
            let m := mload(0x40)
            mstore(m, 32)
            mstore(add(m, 32), 32)
            mstore(add(m, 64), 32)
            mstore(add(m, 96), x)
            mstore(add(m, 128), e)
            mstore(add(m, 160), P)
            if iszero(staticcall(gas(), 5, m, 192, m, 32)) { revert(0, 0) }
            r := mload(m)
        }
    }

    function inv(uint256 x) internal view returns (uint256) {
        return pow(x, P - 2);
    }

    /// The adjugate of multiplication by a, over its norm (stark8 Fp3::inv).
    function inv3(uint256 a0, uint256 a1, uint256 a2)
        internal view returns (uint256 c0, uint256 c1, uint256 c2)
    {
        uint256 d0;
        uint256 d1;
        uint256 d2;
        uint256 norm;
        assembly ("memory-safe") {
            d0 := addmod(mulmod(a0, a0, P), sub(P, mulmod(shl(1, a1), a2, P)), P)
            d1 := addmod(mulmod(shl(1, a2), a2, P), sub(P, mulmod(a0, a1, P)), P)
            d2 := addmod(mulmod(a1, a1, P), sub(P, mulmod(a0, a2, P)), P)
            norm := addmod(mulmod(a0, d0, P), mulmod(2, addmod(mulmod(a2, d1, P), mulmod(a1, d2, P), P), P), P)
        }
        uint256 n = inv(norm);
        return scale3(d0, d1, d2, n);
    }
}
