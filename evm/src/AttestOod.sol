// SPDX-License-Identifier: AGPL-3.0-or-later
// NONOS Operating System
pragma solidity 0.8.28;

import {Field} from "./Field.sol";
import {Attest8Constants as K} from "./Attest8Constants.sol";

/// The attestation AIR at the out-of-domain point (air8/src/attest/air.rs):
/// H(z) recomputed from the claims at z and gz, against the chunks' sum.
/// Fp3 vectors live in memory as three words an element.
library AttestOod {
    uint256 internal constant P = 0xFFFFFFFF00000001;
    uint256 internal constant LEAF_DOMAIN = 0x4E4F4E4F534C5633;

    /// The nine periodic columns at y = z^(n/32): Σ_i c_i y^i.
    function periodic(uint256[3] memory z) internal pure returns (uint256[] memory per) {
        uint256[] memory yp = new uint256[](96);
        (uint256 y0, uint256 y1, uint256 y2) = (z[0], z[1], z[2]);
        for (uint256 i = 0; i < 4; i++) (y0, y1, y2) = Field.mul3(y0, y1, y2, y0, y1, y2);
        (uint256 a0, uint256 a1, uint256 a2) = (1, 0, 0);
        for (uint256 i = 0; i < 96; i += 3) {
            (yp[i], yp[i + 1], yp[i + 2]) = (a0, a1, a2);
            (a0, a1, a2) = Field.mul3(a0, a1, a2, y0, y1, y2);
        }
        bytes memory c = K.PERIODIC;
        per = new uint256[](27);
        for (uint256 j = 0; j < 9; j++) {
            per[3 * j] = column(c, j, yp, 0);
            per[3 * j + 1] = column(c, j, yp, 1);
            per[3 * j + 2] = column(c, j, yp, 2);
        }
    }

    /// Coordinate `r` of column j at y: Σ_i c_{j,i} (y^i)_r, the coefficients
    /// being base-field elements.
    function column(bytes memory c, uint256 j, uint256[] memory yp, uint256 r) internal pure returns (uint256 s) {
        for (uint256 i = 0; i < 32; i++) {
            uint256 ci;
            assembly ("memory-safe") { ci := shr(192, mload(add(add(c, 32), shl(3, add(shl(5, j), i))))) }
            s = addmod(s, mulmod(ci, yp[3 * i + r], P), P);
        }
    }

    /// One Poseidon round over F_p^3 on the eight lanes at `cur`.
    function round(uint256[] memory cur, uint256[] memory per) internal pure returns (uint256[] memory y) {
        uint256[] memory sb = new uint256[](24);
        for (uint256 i = 0; i < 8; i++) {
            (uint256 x0, uint256 x1, uint256 x2) = (cur[3 * (i)], cur[3 * (i) + 1], cur[3 * (i) + 2]);
            (uint256 q0, uint256 q1, uint256 q2) = Field.mul3(x0, x1, x2, x0, x1, x2);
            (uint256 f0, uint256 f1, uint256 f2) = Field.mul3(q0, q1, q2, q0, q1, q2);
            (f0, f1, f2) = Field.mul3(f0, f1, f2, q0, q1, q2);
            (f0, f1, f2) = Field.mul3(f0, f1, f2, x0, x1, x2);
            (sb[3 * (i)], sb[3 * (i) + 1], sb[3 * (i) + 2]) = (f0, f1, f2);
        }
        bytes memory m = K.MDS;
        y = new uint256[](24);
        for (uint256 j = 0; j < 8; j++) {
            (uint256 s0, uint256 s1, uint256 s2) = (per[3 * (j)], per[3 * (j) + 1], per[3 * (j) + 2]);
            for (uint256 i = 0; i < 8; i++) {
                uint256 mji;
                assembly ("memory-safe") { mji := shr(192, mload(add(add(m, 32), shl(3, add(shl(3, j), i))))) }
                (uint256 t0, uint256 t1, uint256 t2) = (sb[3 * (i)], sb[3 * (i) + 1], sb[3 * (i) + 2]);
                (t0, t1, t2) = Field.scale3(t0, t1, t2, mji);
                (s0, s1, s2) = Field.add3(s0, s1, s2, t0, t1, t2);
            }
            (y[3 * (j)], y[3 * (j) + 1], y[3 * (j) + 2]) = (s0, s1, s2);
        }
    }

    /// The nine transition constraints at z (air.rs `eval`).
    function transitions(uint256[] memory cur, uint256[] memory nxt, uint256[] memory per)
        internal pure returns (uint256[] memory out)
    {
        uint256[] memory y = round(cur, per);
        (uint256 l0, uint256 l1, uint256 l2) = (per[3 * (8)], per[3 * (8) + 1], per[3 * (8) + 2]);
        (uint256 b0, uint256 b1, uint256 b2) = (cur[3 * (12)], cur[3 * (12) + 1], cur[3 * (12) + 2]);
        out = new uint256[](27);
        for (uint256 i = 0; i < 4; i++) {
            uint256[3] memory s;
            uint256[3] memory yi;
            uint256[3] memory r;
            (s[0], s[1], s[2]) = (cur[3 * (8 + i)], cur[3 * (8 + i) + 1], cur[3 * (8 + i) + 2]);
            (yi[0], yi[1], yi[2]) = (y[3 * (i)], y[3 * (i) + 1], y[3 * (i) + 2]);
            // next_i - y_i - L b (s_i - y_i)
            (r[0], r[1], r[2]) = Field.sub3(s[0], s[1], s[2], yi[0], yi[1], yi[2]);
            (r[0], r[1], r[2]) = Field.mul3(r[0], r[1], r[2], b0, b1, b2);
            (r[0], r[1], r[2]) = Field.mul3(r[0], r[1], r[2], l0, l1, l2);
            (uint256 n0, uint256 n1, uint256 n2) = (nxt[3 * (i)], nxt[3 * (i) + 1], nxt[3 * (i) + 2]);
            (n0, n1, n2) = Field.sub3(n0, n1, n2, yi[0], yi[1], yi[2]);
            (n0, n1, n2) = Field.sub3(n0, n1, n2, r[0], r[1], r[2]);
            (out[3 * (i)], out[3 * (i) + 1], out[3 * (i) + 2]) = (n0, n1, n2);
            // next_{4+i} - y_{4+i} - L (s_i + b (y_i - s_i) - y_{4+i})
            (r[0], r[1], r[2]) = Field.sub3(yi[0], yi[1], yi[2], s[0], s[1], s[2]);
            (r[0], r[1], r[2]) = Field.mul3(r[0], r[1], r[2], b0, b1, b2);
            (r[0], r[1], r[2]) = Field.add3(r[0], r[1], r[2], s[0], s[1], s[2]);
            (yi[0], yi[1], yi[2]) = (y[3 * (4 + i)], y[3 * (4 + i) + 1], y[3 * (4 + i) + 2]);
            (r[0], r[1], r[2]) = Field.sub3(r[0], r[1], r[2], yi[0], yi[1], yi[2]);
            (r[0], r[1], r[2]) = Field.mul3(r[0], r[1], r[2], l0, l1, l2);
            (n0, n1, n2) = (nxt[3 * (4 + i)], nxt[3 * (4 + i) + 1], nxt[3 * (4 + i) + 2]);
            (n0, n1, n2) = Field.sub3(n0, n1, n2, yi[0], yi[1], yi[2]);
            (n0, n1, n2) = Field.sub3(n0, n1, n2, r[0], r[1], r[2]);
            (out[3 * (4 + i)], out[3 * (4 + i) + 1], out[3 * (4 + i) + 2]) = (n0, n1, n2);
        }
        (uint256 c0, uint256 c1, uint256 c2) = Field.sub3(b0, b1, b2, 1, 0, 0);
        (c0, c1, c2) = Field.mul3(c0, c1, c2, b0, b1, b2);
        (out[3 * (8)], out[3 * (8) + 1], out[3 * (8) + 2]) = (c0, c1, c2);
    }
}
