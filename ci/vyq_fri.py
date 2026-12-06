# NONOS Operating System (AGPL-3.0-or-later)
"""t1_fri.vy's body: the last layer canonical; per query, each layer's leaf
canonical, its value at the query equal to the fold before, folded, and the
last fold equal to the last layer at its point."""

import vyq_fold
from vyq import Q

FRI_HEAD = f'''

@external
@view
def fri(proof: Bytes[70000], offs: uint256[130], pos: uint256[{Q}], es: uint256[{3 * Q}], betas: uint256[9]) -> bool:
    tbl: uint256[192] = TBL
    sinv: uint256[3] = SINV
    last: uint256[24] = empty(uint256[24])
    for j: uint256 in range(8):
        t: uint256 = convert(extract32(proof, C.AT_LAST + 24 * j), uint256)
        last[3 * j] = t >> 192
        last[3 * j + 1] = (t >> 128) & M
        last[3 * j + 2] = (t >> 64) & M
        assert last[3 * j] < P and last[3 * j + 1] < P and last[3 * j + 2] < P, "canonical"
    for k: uint256 in range({Q}):
        e0: uint256 = es[3 * k]
        e1: uint256 = es[3 * k + 1]
        e2: uint256 = es[3 * k + 2]
        p: uint256 = pos[k]
        r0: uint256 = 0
        r1: uint256 = 0
        r2: uint256 = 0
        f0: uint256 = 0
        f1: uint256 = 0
        f2: uint256 = 0
        for l: uint256 in range(3):
            o: uint256 = offs[{Q} * (2 + l) + k]
            sh: uint256 = 15 - 3 * l
            t: uint256 = convert(extract32(proof, o + 16 + 24 * ((p >> sh) & 7)), uint256)
            assert t >> 192 == e0 and (t >> 128) & M == e1 and (t >> 64) & M == e2, "fold"
            # beta over the leaf's point s_l w18^(i 8^l), by its inverse.
            ex: uint256 = ((1 << 18) - ((p & ((1 << sh) - 1)) << (3 * l))) & ((1 << 18) - 1)
            xi: uint256 = sinv[l] * tbl[ex & 63] % P * tbl[64 + ((ex >> 6) & 63)] % P * tbl[128 + (ex >> 12)] % P
            r0 = betas[3 * l] * xi % P
            r1 = betas[3 * l + 1] * xi % P
            r2 = betas[3 * l + 2] * xi % P
'''


END = f'''            e0 = f0
            e1 = f1
            e2 = f2
        # The last layer, its coefficients at s_3 w9^i, by Horner.
        ey: uint256 = (p & 511) << 9
        y: uint256 = S3 * tbl[ey & 63] % P * tbl[64 + ((ey >> 6) & 63)] % P * tbl[128 + (ey >> 12)] % P
        h0: uint256 = 0
        h1: uint256 = 0
        h2: uint256 = 0
        for j: uint256 in range(8):
            h0 = (h0 * y + last[21 - 3 * j]) % P
            h1 = (h1 * y + last[22 - 3 * j]) % P
            h2 = (h2 * y + last[23 - 3 * j]) % P
        assert h0 == e0 and h1 == e1 and h2 == e2, "last"
    return True
'''



def leaf():
    """A FRI leaf's 24 values, canonical, as v0..v23."""
    pad, out = "            ", []
    for q in range(6):
        out.append(f"{pad}w{q}: uint256 = convert(extract32(proof, o + {16 + 32 * q}), uint256)")
        for r in range(4):
            i = 4 * q + r
            out.append(f"{pad}v{i}: uint256 = (w{q} >> {192 - 64 * r}) & M")
            out.append(f"{pad}assert v{i} < P, \"canonical\"")
    return out


def body():
    return "\n".join(leaf() + vyq_fold.fold([f"v{i}" for i in range(24)], "            "))
