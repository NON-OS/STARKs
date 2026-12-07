# NONOS Operating System (AGPL-3.0-or-later)
"""t1_fri.vy's body: per query, each layer's leaf canonical, its value at
the query equal to the fold before, folded; the last fold returned for
t1_last.vy (vyq_last.py) to check against the last layer."""

import vyq_fold
from vyq import FIRST, FOLDS, LOG_L, OFFS, Q, REGION, TBL

def wpow(s, e):
    """s times w^e, e below 2^LOG_L, from the three base-64 digits of TBL."""
    t = [f"tbl[{e} & 63]", f"tbl[unsafe_add(64, ({e} >> 6) & 63)]", f"tbl[unsafe_add(128, {e} >> 12)]"]
    x = s
    for d in t:
        x = f"unsafe_mul({x}, {d}) % P"
    return x


FRI_HEAD = f'''

@external
@view
def fri(layers: Bytes[{FOLDS * REGION[2]}], offs: uint256[{OFFS}], pos: uint256[{Q}], es: uint256[{3 * Q}], betas: uint256[{3 * FOLDS}]) -> uint256[{3 * Q}]:
    tbl: uint256[{len(TBL)}] = TBL
    sinv: uint256[{FOLDS}] = SINV
    # Bound, here and below: every index and offset is below 2^24, every
    # value below p, so no unchecked sum or product of two overflows.
    fs: uint256[{3 * Q}] = empty(uint256[{3 * Q}])
    for k: uint256 in range({Q}):
        e0: uint256 = es[unsafe_mul(3, k)]
        e1: uint256 = es[unsafe_add(unsafe_mul(3, k), 1)]
        e2: uint256 = es[unsafe_add(unsafe_mul(3, k), 2)]
        p: uint256 = pos[k]
        r0: uint256 = 0
        r1: uint256 = 0
        r2: uint256 = 0
        f0: uint256 = 0
        f1: uint256 = 0
        f2: uint256 = 0
        for l: uint256 in range({FOLDS}):
            # The region of layer l starts at {REGION[2]} l in layers.
            o: uint256 = unsafe_add(unsafe_sub(offs[unsafe_add(unsafe_mul({Q}, unsafe_add(2, l)), k)], offs[unsafe_add({FIRST + 2}, l)]), unsafe_mul({REGION[2]}, l))
            sh: uint256 = unsafe_sub({LOG_L - 3}, unsafe_mul(3, l))
            t: uint256 = convert(extract32(layers, unsafe_add(unsafe_add(o, 16), unsafe_mul(24, (p >> sh) & 7))), uint256)
            assert t >> 192 == e0 and (t >> 128) & M == e1 and (t >> 64) & M == e2, "fold"
            # beta over the point of the leaf, s_l w^(i 8^l), by its inverse.
            msk: uint256 = unsafe_sub(ONE << sh, ONE)
            ex: uint256 = unsafe_sub(NL, (p & msk) << unsafe_mul(3, l)) & unsafe_sub(NL, ONE)
            xi: uint256 = {wpow("sinv[l]", "ex")}
            r0 = unsafe_mul(betas[unsafe_mul(3, l)], xi) % P
            r1 = unsafe_mul(betas[unsafe_add(unsafe_mul(3, l), 1)], xi) % P
            r2 = unsafe_mul(betas[unsafe_add(unsafe_mul(3, l), 2)], xi) % P
'''


END = f'''            e0 = f0
            e1 = f1
            e2 = f2
        fs[unsafe_mul(3, k)] = e0
        fs[unsafe_add(unsafe_mul(3, k), 1)] = e1
        fs[unsafe_add(unsafe_mul(3, k), 2)] = e2
    return fs
'''


def leaf():
    """A FRI leaf's 24 values, canonical, as v0..v23."""
    pad, out = "            ", []
    for q in range(6):
        out.append(f"{pad}w{q}: uint256 = convert(extract32(layers, unsafe_add(o, {16 + 32 * q})), uint256)")
        for r in range(4):
            i = 4 * q + r
            out.append(f"{pad}v{i}: uint256 = (w{q} >> {192 - 64 * r}) & M")
            out.append(f"{pad}assert v{i} < P, \"canonical\"")
    return out


def body():
    return "\n".join(leaf() + vyq_fold.fold([f"v{i}" for i in range(24)], "            "))
