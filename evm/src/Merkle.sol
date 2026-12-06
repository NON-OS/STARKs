// SPDX-License-Identifier: AGPL-3.0-or-later
// NONOS Operating System
pragma solidity 0.8.28;

/// Keccak-256 Merkle paths read straight from calldata (stark8/src/merkle.rs):
/// a leaf hashes its row's big-endian u64 values, a node its children's 64
/// bytes. The index bit picks which half of the scratch word pair the running
/// hash goes in, without a branch.
library Merkle {
    /// The hash of `len` bytes of calldata at `off`, through memory at `buf`.
    function leaf(uint256 buf, uint256 off, uint256 len) internal pure returns (bytes32 h) {
        assembly ("memory-safe") {
            calldatacopy(buf, off, len)
            h := keccak256(buf, len)
        }
    }

    /// Whether `h` at index `i` reaches `root` by the `depth` siblings at `off`.
    function check(bytes32 h, uint256 i, uint256 off, uint256 depth, bytes32 root) internal pure returns (bool ok) {
        assembly ("memory-safe") {
            let end := add(off, shl(5, depth))
            for {} lt(off, end) { off := add(off, 32) } {
                let b := shl(5, and(i, 1))
                mstore(b, h)
                mstore(xor(b, 32), calldataload(off))
                h := keccak256(0, 64)
                i := shr(1, i)
            }
            ok := eq(h, root)
        }
    }
}
