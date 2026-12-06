// SPDX-License-Identifier: AGPL-3.0-or-later
// NONOS Operating System
pragma solidity 0.8.28;

import {Field} from "./Field.sol";
import {AttestOod as O} from "./AttestOod.sol";
import {Attest8Constants as K} from "./Attest8Constants.sol";

/// The composition identity at z (stark8/src/stark/verify.rs):
///
///   Σ_c α^c C_c(z) Π_{i exempt}(z - g^i) / (z^n - 1) + Σ_b α^{C+b} (t_b(z) - v_b) / (z - g^{r_b})
///     = Σ_j z^{j·stride} H'_j(z).
library Compose {
    uint256 internal constant P = 0xFFFFFFFF00000001;
    uint256 internal constant BIT = 12;

    function pow3(uint256[3] memory z, uint256 e) internal pure returns (uint256 r0, uint256 r1, uint256 r2) {
        (r0, r1, r2) = (1, 0, 0);
        (uint256 b0, uint256 b1, uint256 b2) = (z[0], z[1], z[2]);
        while (e > 0) {
            if (e & 1 == 1) (r0, r1, r2) = Field.mul3(r0, r1, r2, b0, b1, b2);
            (b0, b1, b2) = Field.mul3(b0, b1, b2, b0, b1, b2);
            e >>= 1;
        }
    }

    /// The transition factor Π_{exempt}(z - g^i) / (z^n - 1).
    function factor(uint256[3] memory z) internal view returns (uint256 f0, uint256 f1, uint256 f2) {
        (f0, f1, f2) = (1, 0, 0);
        uint256 gi = Field.pow(K.G, K.EXEMPT_START);
        for (uint256 i = 0; i < K.EXEMPT_LEN; i++) {
            (f0, f1, f2) = Field.mul3(f0, f1, f2, addmod(z[0], P - gi, P), z[1], z[2]);
            gi = mulmod(gi, K.G, P);
        }
        (uint256 n0, uint256 n1, uint256 n2) = pow3(z, K.N);
        (n0, n1, n2) = Field.inv3(addmod(n0, P - 1, P), n1, n2);
        (f0, f1, f2) = Field.mul3(f0, f1, f2, n0, n1, n2);
    }

    /// One boundary term α (t(z) - v) / (z - g^row).
    function boundary(uint256[] memory alpha, uint256 ai, uint256[] memory tz, uint256 col, uint256 v, uint256[3] memory zinv)
        internal pure returns (uint256, uint256, uint256)
    {
        (uint256 t0, uint256 t1, uint256 t2) = (tz[3 * (col)], tz[3 * (col) + 1], tz[3 * (col) + 2]);
        (t0, t1, t2) = Field.sub3(t0, t1, t2, v, 0, 0);
        (t0, t1, t2) = Field.mul3(t0, t1, t2, zinv[0], zinv[1], zinv[2]);
        (uint256 a0, uint256 a1, uint256 a2) = (alpha[3 * (ai)], alpha[3 * (ai) + 1], alpha[3 * (ai) + 2]);
        return Field.mul3(t0, t1, t2, a0, a1, a2);
    }

    function denInv(uint256[3] memory z, uint256 row) internal view returns (uint256[3] memory r) {
        uint256 g = Field.pow(K.G, row);
        (r[0], r[1], r[2]) = Field.inv3(addmod(z[0], P - g, P), z[1], z[2]);
    }

    /// Whether the claims at z satisfy the identity, for the statement `w`.
    function holds(
        uint256[] memory out,
        uint256[] memory alpha,
        uint256[] memory tz,
        uint256[] memory cz,
        uint256[3] memory z,
        uint256[9] calldata w
    ) internal view returns (bool) {
        (uint256 f0, uint256 f1, uint256 f2) = factor(z);
        uint256[3] memory h;
        for (uint256 c = 0; c < 9; c++) {
            (uint256 o0, uint256 o1, uint256 o2) = (out[3 * (c)], out[3 * (c) + 1], out[3 * (c) + 2]);
            (uint256 a0, uint256 a1, uint256 a2) = (alpha[3 * (c)], alpha[3 * (c) + 1], alpha[3 * (c) + 2]);
            (o0, o1, o2) = Field.mul3(o0, o1, o2, a0, a1, a2);
            (h[0], h[1], h[2]) = Field.add3(h[0], h[1], h[2], o0, o1, o2);
        }
        (h[0], h[1], h[2]) = Field.mul3(h[0], h[1], h[2], f0, f1, f2);
        uint256[3] memory d = denInv(z, 0);
        uint256[8] memory row0 = [O.LEAF_DOMAIN, w[4], w[5], w[6], w[7], w[8], 0, 0];
        for (uint256 i = 0; i < 8; i++) {
            (f0, f1, f2) = boundary(alpha, 9 + i, tz, i, row0[i], d);
            (h[0], h[1], h[2]) = Field.add3(h[0], h[1], h[2], f0, f1, f2);
        }
        (f0, f1, f2) = boundary(alpha, 17, tz, BIT, 0, denInv(z, K.ROOT_ROW - 1));
        (h[0], h[1], h[2]) = Field.add3(h[0], h[1], h[2], f0, f1, f2);
        d = denInv(z, K.ROOT_ROW);
        for (uint256 i = 0; i < 4; i++) {
            (f0, f1, f2) = boundary(alpha, 18 + i, tz, i, w[i], d);
            (h[0], h[1], h[2]) = Field.add3(h[0], h[1], h[2], f0, f1, f2);
        }
        (uint256 s0, uint256 s1, uint256 s2) = pow3(z, K.STRIDE);
        (f0, f1, f2) = (0, 0, 0);
        for (uint256 j = K.CHUNKS; j > 0; j--) {
            (f0, f1, f2) = Field.mul3(f0, f1, f2, s0, s1, s2);
            (uint256 c0, uint256 c1, uint256 c2) = (cz[3 * (j - 1)], cz[3 * (j - 1) + 1], cz[3 * (j - 1) + 2]);
            (f0, f1, f2) = Field.add3(f0, f1, f2, c0, c1, c2);
        }
        return f0 == h[0] && f1 == h[1] && f2 == h[2];
    }
}
