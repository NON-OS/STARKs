# NONOS Operating System (AGPL-3.0-or-later)
"""t1_last.vy's body: the last layer's coefficients canonical, and each
query's last fold equal to the last layer at the query's point, as sums
over the point's powers unrolled at constant indices."""

from vyq import FOLDS, LAST, LAST_BYTES, LOG_L, Q, TBL
from vyq_fri import wpow

READ = f"""    lc: uint256[{3 * LAST}] = empty(uint256[{3 * LAST}])
    for j: uint256 in range({LAST}):
        t: uint256 = convert(extract32(last, unsafe_mul(24, j)), uint256)
        c0: uint256 = t >> 192
        c1: uint256 = (t >> 128) & M
        c2: uint256 = (t >> 64) & M
        assert c0 < P and c1 < P and c2 < P, "canonical"
        lc[unsafe_mul(3, j)] = c0
        lc[unsafe_add(unsafe_mul(3, j), 1)] = c1
        lc[unsafe_add(unsafe_mul(3, j), 2)] = c2"""
# Three lazy sums over the powers of y: each product below 2^128, the 64 of
# them below 2^134, reduced once.
HORNER = "\n".join(
    [f"        h{c}: uint256 = lc[{c}]" for c in range(3)] + ["        yj: uint256 = y"]
    + [ln for j in range(1, LAST) for ln in
       [f"        h{c} = unsafe_add(h{c}, unsafe_mul(lc[{3 * j + c}], yj))" for c in range(3)]
       + ([f"        yj = unsafe_mul(yj, y) % P"] if j < LAST - 1 else [])]
    + [f"        h{c} = h{c} % P" for c in range(3)])
BODY = f'''

@external
@view
def last(last: Bytes[{LAST_BYTES}], pos: uint256[{Q}], fs: uint256[{3 * Q}]) -> bool:
    tbl: uint256[{len(TBL)}] = TBL
    # Bound: every value below p, so no unchecked sum or product of two
    # overflows.
{READ}
    for k: uint256 in range({Q}):
        # The last layer, its {LAST} coefficients at s w^i.
        ey: uint256 = (pos[k] & {(1 << (LOG_L - 3 * FOLDS)) - 1}) << {3 * FOLDS}
        y: uint256 = {wpow("S3", "ey")}
{HORNER}
        assert h0 == fs[unsafe_mul(3, k)] and h1 == fs[unsafe_add(unsafe_mul(3, k), 1)] and h2 == fs[unsafe_add(unsafe_mul(3, k), 2)], "last"
    return True
'''
