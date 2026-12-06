// SPDX-License-Identifier: AGPL-3.0-or-later
// NONOS Operating System
pragma solidity 0.8.28;

import {Field} from "./Field.sol";
import {Merkle} from "./Merkle.sol";
import {Fold} from "./Fold.sol";
import {Attest8Constants as K} from "./Attest8Constants.sol";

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

/// One query's DEEP value (stark8/src/stark/deep.rs `at`): from the trace row
/// and the composition row at `off`, at the point x of the commitment domain,
///
///   D(x) = (Σ γ_i t_i + Σ γ''_j H'_j - a) / (x - z) + (Σ γ'_i t_i - b) / (x - gz) + G(x).
///
/// One inversion serves both denominators: with I = 1 / ((x - z)(x - gz)),
/// 1 / (x - z) = (x - gz) I and 1 / (x - gz) = (x - z) I.
library Deep {
    uint256 internal constant P = 0xFFFFFFFF00000001;

    function u64(uint256 off) internal pure returns (uint256 v) {
        assembly ("memory-safe") { v := shr(192, calldataload(off)) }
    }

    function sums(Ctx memory c, uint256 off) internal pure returns (uint256[3] memory s1, uint256[3] memory s2) {
        uint256 w = K.WIDTH;
        uint256[] memory g = c.gammas;
        for (uint256 i = 0; i < w; i++) {
            uint256 t = u64(off + 8 * i);
            (uint256 e0, uint256 e1, uint256 e2) = Field.scale3(g[3 * i], g[3 * i + 1], g[3 * i + 2], t);
            (s1[0], s1[1], s1[2]) = Field.add3(s1[0], s1[1], s1[2], e0, e1, e2);
            uint256 j = 3 * (w + i);
            (e0, e1, e2) = Field.scale3(g[j], g[j + 1], g[j + 2], t);
            (s2[0], s2[1], s2[2]) = Field.add3(s2[0], s2[1], s2[2], e0, e1, e2);
        }
        uint256 h = off + 8 * w + 32 * K.LOG_L;
        for (uint256 j = 0; j < K.CHUNKS; j++) {
            uint256 k = 3 * (2 * w + j);
            (uint256 e0, uint256 e1, uint256 e2) =
                Field.mul3(g[k], g[k + 1], g[k + 2], u64(h + 24 * j), u64(h + 24 * j + 8), u64(h + 24 * j + 16));
            (s1[0], s1[1], s1[2]) = Field.add3(s1[0], s1[1], s1[2], e0, e1, e2);
        }
        (s1[0], s1[1], s1[2]) = Field.sub3(s1[0], s1[1], s1[2], c.a[0], c.a[1], c.a[2]);
        (s2[0], s2[1], s2[2]) = Field.sub3(s2[0], s2[1], s2[2], c.b[0], c.b[1], c.b[2]);
    }

    function at(Ctx memory c, uint256 off, uint256 x) internal view returns (uint256 v0, uint256 v1, uint256 v2) {
        (uint256[3] memory s1, uint256[3] memory s2) = sums(c, off);
        (uint256 d0, uint256 d1, uint256 d2) = Field.sub3(x, 0, 0, c.z[0], c.z[1], c.z[2]);
        (uint256 e0, uint256 e1, uint256 e2) = Field.sub3(x, 0, 0, c.gz[0], c.gz[1], c.gz[2]);
        (uint256 i0, uint256 i1, uint256 i2) = Field.mul3(d0, d1, d2, e0, e1, e2);
        (i0, i1, i2) = Field.inv3(i0, i1, i2);
        (e0, e1, e2) = Field.mul3(s1[0], s1[1], s1[2], e0, e1, e2);
        (d0, d1, d2) = Field.mul3(s2[0], s2[1], s2[2], d0, d1, d2);
        (v0, v1, v2) = Field.add3(e0, e1, e2, d0, d1, d2);
        (v0, v1, v2) = Field.mul3(v0, v1, v2, i0, i1, i2);
        uint256 m = off + 8 * K.WIDTH + 32 * K.LOG_L + 24 * K.CHUNKS;
        (v0, v1, v2) = Field.add3(v0, v1, v2, u64(m), u64(m + 8), u64(m + 16));
    }
}
