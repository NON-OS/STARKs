// SPDX-License-Identifier: AGPL-3.0-or-later
// NONOS Operating System
pragma solidity 0.8.28;

/// What every query reads besides its own openings.
struct Ctx {
    uint256[3] z;
    uint256[3] gz;
    /// Σ γ_i t_i(z) + Σ γ''_j H'_j(z), and Σ γ'_i t_i(gz): the DEEP sum's constant parts.
    uint256[3] a;
    uint256[3] b;
    uint256[] gammas;
    uint256[] betas;
    bytes32[] roots;
    bytes32 traceRoot;
    bytes32 compRoot;
    uint256 buf;
}

/// A big-endian u64 at a calldata offset: how the wire carries every field element.
library Wire {
    function u64(uint256 off) internal pure returns (uint256 v) {
        assembly ("memory-safe") { v := shr(192, calldataload(off)) }
    }
}
