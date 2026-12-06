# pragma version 0.4.3
# SPDX-License-Identifier: AGPL-3.0-or-later
# NONOS Operating System
"""
@title The transfer AIR's periodic columns at z
@notice Twelve columns of period 32 (Poseidon2's round constants and step
        selectors) at z^128, two of period 64 (the range check's) at z^64,
        each by Horner on its coefficients (transfer_rules.PERIODIC).
"""

import f3
import transfer_rules as R

P: constant(uint256) = 18446744069414584321
MASK: constant(uint256) = 18446744073709551615


@internal
@pure
def packed(t: uint256, i: uint256) -> uint256:
    return (t >> (64 * (i % 4))) & MASK


@internal
@view
def periodic_at(z: uint256[3]) -> uint256[42]:
    """Each periodic column at z: period 32 at z^128, period 64 at z^64."""
    y: uint256[3] = z
    for _: uint256 in range(6):
        y[0], y[1], y[2] = f3.mul3(y[0], y[1], y[2], y[0], y[1], y[2])
    y64: uint256[3] = y
    y[0], y[1], y[2] = f3.mul3(y[0], y[1], y[2], y[0], y[1], y[2])
    out: uint256[42] = empty(uint256[42])
    tbl: uint256[R.PERIODIC_WORDS] = R.PERIODIC
    for c: uint256 in range(14):
        m: uint256 = 32
        base: uint256 = 32 * c
        pt: uint256[3] = y
        if c >= 12:
            m = 64
            base = 384 + 64 * (c - 12)
            pt = y64
        a: uint256[3] = empty(uint256[3])
        for j: uint256 in range(64):
            if j == m:
                break
            k: uint256 = base + m - 1 - j
            a[0], a[1], a[2] = f3.mul3(a[0], a[1], a[2], pt[0], pt[1], pt[2])
            a[0] = (a[0] + self.packed(tbl[k // 4], k)) % P
        out[3 * c] = a[0]
        out[3 * c + 1] = a[1]
        out[3 * c + 2] = a[2]
    return out
