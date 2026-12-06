// SPDX-License-Identifier: AGPL-3.0-or-later
// NONOS Operating System
pragma solidity 0.8.28;

/// The format 8 transcript (stark8/src/transcript.rs): a Keccak-256 chain
/// whose state and draw counter live in two words of memory at `t`, followed
/// by a scratch buffer of `SCRATCH` bytes for the hash inputs.
///
///   absorb:  s <- H(s || 0x00 || data), counter <- 0
///   squeeze: H(s || 0x01 || counter as 8 big-endian bytes), counter += 1
///   grind:   H(s || 0x02 || nonce) starts with g zero bits, then absorb nonce
library Transcript {
    uint256 internal constant P = 0xFFFFFFFF00000001;
    uint256 internal constant SCRATCH = 1024;

    /// A transcript at state `s`, with its scratch.
    function at(bytes32 s) internal pure returns (uint256 t) {
        assembly ("memory-safe") {
            t := mload(0x40)
            mstore(0x40, add(t, add(64, SCRATCH)))
            mstore(t, s)
            mstore(add(t, 32), 0)
        }
    }

    function absorbCalldata(uint256 t, uint256 off, uint256 len) internal pure {
        assembly ("memory-safe") {
            let b := add(t, 64)
            mstore(b, mload(t))
            mstore8(add(b, 32), 0)
            calldatacopy(add(b, 33), off, len)
            mstore(t, keccak256(b, add(33, len)))
            mstore(add(t, 32), 0)
        }
    }

    function absorbMemory(uint256 t, uint256 ptr, uint256 len) internal pure {
        assembly ("memory-safe") {
            let b := add(t, 64)
            mstore(b, mload(t))
            mstore8(add(b, 32), 0)
            mcopy(add(b, 33), ptr, len)
            mstore(t, keccak256(b, add(33, len)))
            mstore(add(t, 32), 0)
        }
    }

    function absorbWord(uint256 t, bytes32 w) internal pure {
        assembly ("memory-safe") {
            let b := add(t, 64)
            mstore(b, mload(t))
            mstore8(add(b, 32), 0)
            mstore(add(b, 33), w)
            mstore(t, keccak256(b, 65))
            mstore(add(t, 32), 0)
        }
    }

    function squeeze(uint256 t) internal pure returns (uint256 h) {
        assembly ("memory-safe") {
            let b := add(t, 64)
            let c := mload(add(t, 32))
            mstore(b, mload(t))
            mstore8(add(b, 32), 1)
            mstore(add(b, 33), shl(192, c))
            h := keccak256(b, 41)
            mstore(add(t, 32), add(c, 1))
        }
    }

    /// A uniform element of F_p: the first of a block's four big-endian
    /// words below p, a fresh block when none is.
    function drawFp(uint256 t) internal pure returns (uint256 x) {
        while (true) {
            uint256 h = squeeze(t);
            for (uint256 i = 0; i < 4; i++) {
                x = (h >> (192 - 64 * i)) & 0xFFFFFFFFFFFFFFFF;
                if (x < P) return x;
            }
        }
    }

    /// A uniform element of F_p^3 from one squeezed block: its first three
    /// big-endian words, the block redrawn unless all three are below p.
    function drawFp3(uint256 t) internal pure returns (uint256 a, uint256 b, uint256 c) {
        while (true) {
            uint256 h = squeeze(t);
            (a, b, c) = (h >> 192, (h >> 128) & 0xFFFFFFFFFFFFFFFF, (h >> 64) & 0xFFFFFFFFFFFFFFFF);
            if (a < P && b < P && c < P) return (a, b, c);
        }
    }

    /// The low `bits` bits of a squeezed block's first big-endian word.
    function drawIndex(uint256 t, uint256 bits) internal pure returns (uint256) {
        return (squeeze(t) >> 192) & ((1 << bits) - 1);
    }

    /// Whether `nonce` meets a `bits`-bit grind; absorbed either way.
    function grind(uint256 t, uint256 nonce, uint256 bits) internal pure returns (bool ok) {
        assembly ("memory-safe") {
            let b := add(t, 64)
            mstore(b, mload(t))
            mstore8(add(b, 32), 2)
            mstore(add(b, 33), shl(192, nonce))
            ok := iszero(shr(sub(256, bits), keccak256(b, 41)))
            if iszero(bits) { ok := 1 }
            mstore(add(b, 32), 0)
            mstore(add(b, 33), shl(192, nonce))
            mstore(t, keccak256(b, 41))
            mstore(add(t, 32), 0)
        }
    }
}
