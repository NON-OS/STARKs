// SPDX-License-Identifier: AGPL-3.0-or-later
// NONOS Operating System
pragma solidity 0.8.28;

import {Field} from "./Field.sol";
import {Merkle} from "./Merkle.sol";
import {Fold} from "./Fold.sol";
import {Ctx} from "./Deep.sol";
import {Attest8Constants as K} from "./Attest8Constants.sol";

/// One query through FRI (stark8/src/fri/verify.rs): layer l's leaf i_l holds
/// the eight values at x ζ^k, x = s_l ω_l^{i_l}; the query's value sits at k_l,
/// it folds to index i_l of layer l + 1, and the last fold must equal the
/// polynomial sent in the clear.
library Fri {
    uint256 internal constant P = 0xFFFFFFFF00000001;
    uint256 internal constant SHIFT = 7;

    function u64(uint256 off) internal pure returns (uint256 v) {
        assembly ("memory-safe") { v := shr(192, calldataload(off)) }
    }

    /// x^{-1} for index i of layer l: s^{-8^l} ω_L^{-8^l i}.
    function xInv(uint256 l, uint256 i) internal view returns (uint256) {
        uint256 e = ((1 << K.LOG_L) - ((i << (3 * l)) & ((1 << K.LOG_L) - 1))) & ((1 << K.LOG_L) - 1);
        return mulmod(Field.pow(K.SHIFT_INV, 1 << (3 * l)), Field.pow(K.OMEGA_L, e), P);
    }

    /// Whether the query at `pos`, whose openings start at `off`, folds from
    /// `v` (its DEEP value) to the last layer. `last` is the last layer's
    /// coefficients' offset.
    function check(Ctx memory c, uint256 off, uint256 pos, uint256[3] memory v, uint256 last) internal view returns (bool) {
        uint256 idx = pos;
        uint256 log = K.LOG_L;
        for (uint256 l = 0; l < K.FOLDS; l++) {
            uint256 m = 1 << (log - 3);
            (uint256 i, uint256 k) = (idx & (m - 1), idx >> (log - 3));
            if (!Merkle.check(Merkle.leaf(c.buf, off, 192), i, off + 192, log - 3, c.roots[l])) return false;
            uint256 at = off + 24 * k;
            if (u64(at) != v[0] || u64(at + 8) != v[1] || u64(at + 16) != v[2]) return false;
            (v[0], v[1], v[2]) = Fold.fold(c.buf, off, xInv(l, i), c.betas[3 * l], c.betas[3 * l + 1], c.betas[3 * l + 2]);
            off += 192 + 32 * (log - 3);
            (idx, log) = (i, log - 3);
        }
        uint256 y = mulmod(Field.pow(SHIFT, 1 << (3 * K.FOLDS)), Field.pow(K.OMEGA_L, idx << (3 * K.FOLDS)), P);
        (uint256 a0, uint256 a1, uint256 a2) = (0, 0, 0);
        for (uint256 j = K.LAST; j > 0; j--) {
            (a0, a1, a2) = Field.scale3(a0, a1, a2, y);
            uint256 o = last + 24 * (j - 1);
            (a0, a1, a2) = Field.add3(a0, a1, a2, u64(o), u64(o + 8), u64(o + 16));
        }
        return a0 == v[0] && a1 == v[1] && a2 == v[2];
    }
}
