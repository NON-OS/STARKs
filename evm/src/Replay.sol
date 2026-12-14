// SPDX-License-Identifier: AGPL-3.0-or-later
// NONOS Operating System
pragma solidity 0.8.28;

import {Field} from "./Field.sol";
import {Transcript as T} from "./Transcript.sol";
import {Ctx, Wire} from "./Ctx.sol";
import {Attest8Constants as K} from "./Attest8Constants.sol";

/// The transcript after the composition identity (stark8/src/stark/verify.rs):
/// the DEEP coefficients and their constant parts, FRI's commit phase, and the
/// words the query blocks read.
library Replay {
    uint256 internal constant W = K.WIDTH;
    uint256 internal constant DN = 69 + 48 * W + 24 * K.CHUNKS;
    uint256 internal constant FR = DN + 8;
    uint256 internal constant FN = FR + 32 * K.FOLDS;
    uint256 internal constant LAST = FN + 8 * K.FOLDS;
    uint256 internal constant QN = LAST + 24 * K.LAST;

    /// The DEEP coefficients as drawn (docs/01-protocol.md, section 1.4): γ for each
    /// column, γ'' for each chunk, δ, then γ' for each column; laid out as γ for
    /// t(z), δ γ' for t(gz) and γ'' for the chunks, the weights the sums below read.
    function gammas(uint256 t) internal pure returns (uint256[] memory g) {
        g = new uint256[](3 * (2 * W + K.CHUNKS));
        for (uint256 i = 0; i < W; i++) (g[3 * i], g[3 * i + 1], g[3 * i + 2]) = T.drawFp3(t);
        for (uint256 j = 0; j < K.CHUNKS; j++) {
            uint256 k = 3 * (2 * W + j);
            (g[k], g[k + 1], g[k + 2]) = T.drawFp3(t);
        }
        (uint256 d0, uint256 d1, uint256 d2) = T.drawFp3(t);
        for (uint256 i = 0; i < W; i++) {
            uint256 j = 3 * (W + i);
            (uint256 e0, uint256 e1, uint256 e2) = T.drawFp3(t);
            (g[j], g[j + 1], g[j + 2]) = Field.mul3(d0, d1, d2, e0, e1, e2);
        }
    }

    /// The DEEP sum's constant parts: a = Σ γ t(z) + Σ γ'' H'(z), b = Σ γ' t(gz).
    function constants(Ctx memory c, uint256[] memory tz, uint256[] memory tgz, uint256[] memory cz) internal pure {
        uint256[] memory g = c.gammas;
        for (uint256 i = 0; i < W; i++) {
            (uint256 e0, uint256 e1, uint256 e2) = Field.mul3(g[3 * i], g[3 * i + 1], g[3 * i + 2], tz[3 * i], tz[3 * i + 1], tz[3 * i + 2]);
            (c.a[0], c.a[1], c.a[2]) = Field.add3(c.a[0], c.a[1], c.a[2], e0, e1, e2);
            uint256 j = 3 * (W + i);
            (e0, e1, e2) = Field.mul3(g[j], g[j + 1], g[j + 2], tgz[3 * i], tgz[3 * i + 1], tgz[3 * i + 2]);
            (c.b[0], c.b[1], c.b[2]) = Field.add3(c.b[0], c.b[1], c.b[2], e0, e1, e2);
        }
        for (uint256 j = 0; j < K.CHUNKS; j++) {
            uint256 k = 3 * (2 * W + j);
            (uint256 e0, uint256 e1, uint256 e2) = Field.mul3(g[k], g[k + 1], g[k + 2], cz[3 * j], cz[3 * j + 1], cz[3 * j + 2]);
            (c.a[0], c.a[1], c.a[2]) = Field.add3(c.a[0], c.a[1], c.a[2], e0, e1, e2);
        }
    }

    /// FRI's commit phase: each layer's root, its grind and β; the last layer; the query grind.
    function replay(uint256 t, uint256 b, Ctx memory c) internal pure returns (bool) {
        c.roots = new bytes32[](K.FOLDS);
        c.betas = new uint256[](3 * K.FOLDS);
        for (uint256 l = 0; l < K.FOLDS; l++) {
            uint256 at = b + FR + 32 * l;
            uint256 r;
            assembly ("memory-safe") { r := calldataload(at) }
            c.roots[l] = bytes32(r);
            T.absorbWord(t, c.roots[l]);
            if (!T.grind(t, Wire.u64(b + FN + 8 * l), K.COMMIT_GRIND)) return false;
            (c.betas[3 * l], c.betas[3 * l + 1], c.betas[3 * l + 2]) = T.drawFp3(t);
        }
        T.absorbCalldata(t, b + LAST, 24 * K.LAST);
        return T.grind(t, Wire.u64(b + QN), K.QUERY_GRIND);
    }

    function ptr(uint256[] memory a) internal pure returns (uint256 p) {
        assembly ("memory-safe") { p := add(a, 32) }
    }

    function bptr(bytes memory a) internal pure returns (uint256 p) {
        assembly ("memory-safe") { p := add(a, 32) }
    }

    /// The words QueryYul reads (its documentation gives the layout).
    function context(uint256 b, Ctx memory c) internal pure returns (uint256 cw, uint256 tw) {
        uint256[] memory x = new uint256[](19);
        for (uint256 i = 0; i < 3; i++) (x[i], x[3 + i], x[6 + i], x[9 + i]) = (c.z[i], c.gz[i], c.a[i], c.b[i]);
        (x[12], x[13], x[14]) = (uint256(c.traceRoot), uint256(c.compRoot), b + LAST);
        uint256[] memory roots = new uint256[](K.FOLDS);
        for (uint256 l = 0; l < K.FOLDS; l++) roots[l] = uint256(c.roots[l]);
        (x[15], x[16], x[17], x[18]) = (ptr(c.gammas), ptr(c.betas), ptr(roots), c.buf);
        uint256[] memory t = new uint256[](4);
        (t[0], t[1], t[2], t[3]) = (bptr(K.OMEGA_POW), bptr(K.OMEGA_INV_POW), bptr(K.SHIFT_POW), bptr(K.SHIFT_INV_POW));
        (cw, tw) = (ptr(x), ptr(t));
    }
}
