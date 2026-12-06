# NONOS Operating System (AGPL-3.0-or-later)
"""t1_fri.vy's body: the last layer canonical; per query, each layer's leaf
canonical, its value at the query equal to the fold before, folded, and the
last fold equal to the last layer at its point."""

import vyq_fold
from vyq import Q

def w18(s, e):
    """s times w18^e, e below 2^18, from TBL's three base-64 digits."""
    t = [f"tbl[{e} & 63]", f"tbl[unsafe_add(64, ({e} >> 6) & 63)]", f"tbl[unsafe_add(128, {e} >> 12)]"]
    x = s
    for d in t:
        x = f"unsafe_mul({x}, {d}) % P"
    return x


LAST = "\n".join(
    [f"    t{j}: uint256 = convert(extract32(last, {24 * j}), uint256)" for j in range(8)]
    + [f"    l{3 * j + c}: uint256 = {'t%d >> 192' % j if c == 0 else '(t%d >> %d) & M' % (j, 192 - 64 * c)}"
       for j in range(8) for c in range(3)]
    + [f"    assert l{i} < P, \"canonical\"" for i in range(24)])
HORNER = "\n".join(
    [f"        h{c}: uint256 = l{21 + c}" for c in range(3)]
    + [f"        h{c} = unsafe_add(unsafe_mul(h{c}, y), l{3 * j + c}) % P" for j in reversed(range(7)) for c in range(3)])

FRI_HEAD = f'''

@external
@view
def fri(last: Bytes[200], layers: Bytes[16248], offs: uint256[135], pos: uint256[{Q}], es: uint256[{3 * Q}], betas: uint256[9]) -> bool:
    tbl: uint256[192] = TBL
    sinv: uint256[3] = SINV
    # Bound, here and below: every index and offset is below 2^24, every
    # value below p, so no unchecked sum or product of two overflows.
{LAST}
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
        for l: uint256 in range(3):
            # Layer l's region starts at 5416 l in layers.
            o: uint256 = unsafe_add(unsafe_sub(offs[unsafe_add(unsafe_mul({Q}, unsafe_add(2, l)), k)], offs[unsafe_add(132, l)]), unsafe_mul(5416, l))
            sh: uint256 = unsafe_sub(15, unsafe_mul(3, l))
            t: uint256 = convert(extract32(layers, unsafe_add(unsafe_add(o, 16), unsafe_mul(24, (p >> sh) & 7))), uint256)
            assert t >> 192 == e0 and (t >> 128) & M == e1 and (t >> 64) & M == e2, "fold"
            # beta over the leaf's point s_l w18^(i 8^l), by its inverse.
            msk: uint256 = unsafe_sub(ONE << sh, ONE)
            ex: uint256 = unsafe_sub(N18, (p & msk) << unsafe_mul(3, l)) & unsafe_sub(N18, ONE)
            xi: uint256 = {w18("sinv[l]", "ex")}
            r0 = unsafe_mul(betas[unsafe_mul(3, l)], xi) % P
            r1 = unsafe_mul(betas[unsafe_add(unsafe_mul(3, l), 1)], xi) % P
            r2 = unsafe_mul(betas[unsafe_add(unsafe_mul(3, l), 2)], xi) % P
'''


END = f'''            e0 = f0
            e1 = f1
            e2 = f2
        # The last layer, its coefficients at s_3 w9^i, by Horner.
        ey: uint256 = (p & 511) << 9
        y: uint256 = {w18("S3", "ey")}
{HORNER}
        assert h0 == e0 and h1 == e1 and h2 == e2, "last"
    return True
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
