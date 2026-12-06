// SPDX-License-Identifier: AGPL-3.0-or-later
// NONOS Operating System
pragma solidity 0.8.28;

import {Field} from "./Field.sol";
import {Transcript as T} from "./Transcript.sol";
import {AttestOod as O} from "./AttestOod.sol";
import {Compose} from "./Compose.sol";
import {Ctx, Deep} from "./Deep.sol";
import {QueryYul} from "./QueryYul.sol";
import {Merkle} from "./Merkle.sol";
import {Attest8Constants as K} from "./Attest8Constants.sol";

/// A format 8 attestation proof checked on chain, in the transcript order of
/// stark8/src/stark/verify.rs. A pure static call: no storage, only Keccak,
/// the modexp precompile and arithmetic. Field elements outside Merkle leaves
/// are used modulo p; a non-canonical one changes the transcript and so the
/// challenges, which leaves soundness as it is.
contract Attest8Verifier {
    uint256 internal constant P = 0xFFFFFFFF00000001;
    uint256 internal constant W = K.WIDTH;
    uint256 internal constant TZ = 69;
    uint256 internal constant TGZ = TZ + 24 * W;
    uint256 internal constant CZ = TGZ + 24 * W;
    uint256 internal constant DN = CZ + 24 * K.CHUNKS;
    uint256 internal constant FR = DN + 8;
    uint256 internal constant FN = FR + 32 * K.FOLDS;
    uint256 internal constant LAST = FN + 8 * K.FOLDS;
    uint256 internal constant QN = LAST + 24 * K.LAST;
    uint256 internal constant Q = QN + 8;
    /// A query's trace row and path, then its composition row and path.
    uint256 internal constant ROWS = 2 * 32 * K.LOG_L + 8 * W + 24 * K.CHUNKS + 24;
    /// A query's FRI openings: per layer l, eight values and a path of
    /// LOG_L - 3 - 3l siblings.
    uint256 internal constant FRI_BYTES =
        192 * K.FOLDS + 32 * (K.FOLDS * (K.LOG_L - 3) - 3 * K.FOLDS * (K.FOLDS - 1) / 2);

    function fp3s(uint256 off, uint256 n) internal pure returns (uint256[] memory a) {
        a = new uint256[](3 * n);
        for (uint256 i = 0; i < 3 * n; i++) a[i] = Deep.u64(off + 8 * i);
    }

    /// The statement's bytes, "NONOS-ATTEST-8" and the nine words as 8-byte
    /// big-endian integers (air8/src/attest/air.rs `statement`), absorbed.
    function statement(uint256 t, uint256[9] calldata w) internal pure {
        bytes memory s = abi.encodePacked(
            "NONOS-ATTEST-8", uint64(w[0]), uint64(w[1]), uint64(w[2]), uint64(w[3]),
            uint64(w[4]), uint64(w[5]), uint64(w[6]), uint64(w[7]), uint64(w[8])
        );
        uint256 ptr;
        assembly ("memory-safe") { ptr := add(s, 32) }
        T.absorbMemory(t, ptr, s.length);
    }

    function drawZ(uint256 t) internal pure returns (uint256[3] memory z) {
        while (true) {
            (z[0], z[1], z[2]) = T.drawFp3(t);
            (uint256 a, uint256 b, uint256 c) = Compose.pow3(z, K.N);
            uint256[3] memory zs;
            (zs[0], zs[1], zs[2]) = Field.scale3(z[0], z[1], z[2], K.SHIFT_INV);
            (uint256 d, uint256 e, uint256 f) = Compose.pow3(zs, 1 << K.LOG_L);
            if (!(a == 1 && b == 0 && c == 0) && !(d == 1 && e == 0 && f == 0)) return z;
        }
    }

    /// α^0 .. α^21 for one drawn α: the nine transitions, then the boundaries.
    function alphas(uint256 t) internal pure returns (uint256[] memory alpha) {
        alpha = new uint256[](66);
        (uint256 a0, uint256 a1, uint256 a2) = T.drawFp3(t);
        (uint256 p0, uint256 p1, uint256 p2) = (1, 0, 0);
        for (uint256 i = 0; i < 66; i += 3) {
            (alpha[i], alpha[i + 1], alpha[i + 2]) = (p0, p1, p2);
            (p0, p1, p2) = Field.mul3(p0, p1, p2, a0, a1, a2);
        }
    }

    /// The composition identity at z from the claims in the proof at `b`.
    function ood(uint256 b, uint256[3] memory z, uint256[] memory alpha, uint256[] memory tz, uint256[] memory cz, uint256[9] calldata w)
        internal view returns (bool)
    {
        uint256[] memory out = O.transitions(tz, fp3s(b + TGZ, W), O.periodic(z));
        return Compose.holds(out, alpha, tz, cz, z, w);
    }

    function verify(bytes calldata proof, uint256[9] calldata w) external view returns (bool) {
        if (proof.length != K.PROOF_BYTES || bytes5(proof[0:5]) != bytes5("NOX8\x01")) return false;
        for (uint256 i = 0; i < 9; i++) if (w[i] >= P) return false;
        if (w[8] != 0 && w[8] != 1 && w[8] != 3) return false;
        uint256 b;
        assembly ("memory-safe") { b := proof.offset }
        uint256 t = T.at(bytes32(K.T0));
        statement(t, w);
        T.absorbWord(t, bytes32(K.PERIODIC_DIGEST));
        Ctx memory c;
        c.traceRoot = bytes32(proof[5:37]);
        c.compRoot = bytes32(proof[37:69]);
        T.absorbWord(t, c.traceRoot);
        uint256[] memory alpha = alphas(t);
        T.absorbWord(t, c.compRoot);
        c.z = drawZ(t);
        (c.gz[0], c.gz[1], c.gz[2]) = Field.scale3(c.z[0], c.z[1], c.z[2], K.G);
        uint256[] memory tz = fp3s(b + TZ, W);
        uint256[] memory cz = fp3s(b + CZ, K.CHUNKS);
        if (!ood(b, c.z, alpha, tz, cz, w)) return false;
        T.absorbCalldata(t, b + TZ, 24 * W);
        T.absorbCalldata(t, b + TGZ, 24 * W);
        T.absorbCalldata(t, b + CZ, 24 * K.CHUNKS);
        if (!T.grind(t, Deep.u64(b + DN), K.DEEP_GRIND)) return false;
        return finish(t, b, c, tz, cz);
    }

    function finish(uint256 t, uint256 b, Ctx memory c, uint256[] memory tz, uint256[] memory cz) internal view returns (bool) {
        c.gammas = gammas(t);
        constants(c, tz, fp3s(b + TGZ, W), cz);
        if (!replay(t, b, c)) return false;
        bytes memory scratch = new bytes(1024);
        uint256 buf;
        assembly ("memory-safe") { buf := add(scratch, 32) }
        c.buf = buf;
        return queries(t, b, c);
    }

    /// The independent DEEP coefficients: γ for t(z), γ' for t(gz), γ'' for the chunks.
    function gammas(uint256 t) internal pure returns (uint256[] memory g) {
        g = new uint256[](3 * (2 * W + K.CHUNKS));
        for (uint256 i = 0; i < 2 * W + K.CHUNKS; i++) (g[3 * i], g[3 * i + 1], g[3 * i + 2]) = T.drawFp3(t);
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
            if (!T.grind(t, Deep.u64(b + FN + 8 * l), K.COMMIT_GRIND)) return false;
            (c.betas[3 * l], c.betas[3 * l + 1], c.betas[3 * l + 2]) = T.drawFp3(t);
        }
        T.absorbCalldata(t, b + LAST, 24 * K.LAST);
        return T.grind(t, Deep.u64(b + QN), K.QUERY_GRIND);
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

    function queries(uint256 t, uint256 b, Ctx memory c) internal view returns (bool) {
        (uint256 cw, uint256 tw) = context(b, c);
        for (uint256 q = 0; q < K.QUERIES; q++) {
            uint256 pos = T.drawIndex(t, K.LOG_L);
            if (!QueryYul.check(cw, tw, b + Q + q * (ROWS + FRI_BYTES), pos)) return false;
        }
        return true;
    }

    /// The trace row at `off` and the composition row after its path, each
    /// under its root at `pos`.
    function rowsUnder(Ctx memory c, uint256 off, uint256 pos) internal pure returns (bool) {
        uint256 tl = 8 * W;
        uint256 cl = 24 * K.CHUNKS + 24;
        uint256 comp = off + tl + 32 * K.LOG_L;
        if (!Merkle.check(Merkle.leaf(c.buf, off, tl), pos, off + tl, K.LOG_L, c.traceRoot)) return false;
        return Merkle.check(Merkle.leaf(c.buf, comp, cl), pos, comp + cl, K.LOG_L, c.compRoot);
    }
}
