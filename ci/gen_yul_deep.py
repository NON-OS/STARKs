# NONOS Operating System (AGPL-3.0-or-later)
"""The T1 verifier's DEEP values in Yul, a measurement beside
evm/vyper/t1_rows.vy and t1_deep.vy: the claims canonical and summed against
the gammas; per query, the trace and composition rows' sums, straight-line
from calldata; 1 / (x - z) and 1 / (x - gz) as adjugates over base-field
norms, the norms inverted with one modexp; each query's DEEP value.

    python3 ci/gen_yul_deep.py [--check]

Writes evm/src/T1Deep.sol; with --check, exits 1 if it differs."""

import os

import t1shape
from vyq import K, Q, SHIFT, TBL, W
from vygen import P, ROOT, emit
from yul_deep import HEAD

OUT = os.path.join(ROOT, "evm", "src", "T1Deep.sol")
# Calldata: selector, the proof's pointer, offs, pos, z (3) and the
# gammas, each in place.
OFFS, POS = 36, 36 + 32 * t1shape.OFFS
Z = POS + 32 * t1shape.Q
GAM = Z + 96
PX = "0xFFFFFFFF00000001"


def gam(i, c):
    return f"calldataload({GAM + 32 * (3 * i + c)})"


def rows():
    """Per query k at trace leaf o and composition leaf oc: x = sum gamma_i
    v_i, y = sum gamma_(w+i) v_i over the trace row, x += sum gamma_(2w+j)
    h_j over the chunks; stores x, y and R at 0x3000 + 288 k."""
    pad, out = " " * 16, []
    for i in range(W):
        out.append(f"{pad}{{ let v := shr(192, calldataload(add(o, {16 + 8 * i}))) "
                   f"bad := or(bad, iszero(lt(v, {PX})))")
        out.append(f"{pad}  x0 := add(x0, mul({gam(i, 0)}, v)) x1 := add(x1, mul({gam(i, 1)}, v)) "
                   f"x2 := add(x2, mul({gam(i, 2)}, v))")
        out.append(f"{pad}  y0 := add(y0, mul({gam(W + i, 0)}, v)) y1 := add(y1, mul({gam(W + i, 1)}, v)) "
                   f"y2 := add(y2, mul({gam(W + i, 2)}, v)) }}")
    out.append(f"{pad}x0 := mod(x0, {PX}) x1 := mod(x1, {PX}) x2 := mod(x2, {PX})")
    for j in range(K):
        out.append(f"{pad}{{ let h0 := shr(192, calldataload(add(oc, {16 + 24 * j}))) "
                   f"let h1 := shr(192, calldataload(add(oc, {24 + 24 * j}))) "
                   f"let h2 := shr(192, calldataload(add(oc, {32 + 24 * j})))")
        out.append(f"{pad}  bad := or(bad, iszero(and(and(lt(h0, {PX}), lt(h1, {PX})), lt(h2, {PX}))))")
        out.append(f"{pad}  let u0, u1, u2 := mul3({gam(2 * W + j, 0)}, {gam(2 * W + j, 1)}, "
                   f"{gam(2 * W + j, 2)}, h0, h1, h2)")
        out.append(f"{pad}  x0 := add(x0, u0) x1 := add(x1, u1) x2 := add(x2, u2) }}")
    out.append(f"{pad}let row := add(0x3000, mul(288, k))")
    out.append(f"{pad}mstore(row, mod(x0, {PX})) mstore(add(row, 32), mod(x1, {PX})) "
               f"mstore(add(row, 64), mod(x2, {PX}))")
    out.append(f"{pad}mstore(add(row, 96), mod(y0, {PX})) mstore(add(row, 128), mod(y1, {PX})) "
               f"mstore(add(row, 160), mod(y2, {PX}))")
    for c in range(3):
        at = 16 + 24 * K + 8 * c
        out.append(f"{pad}{{ let r := shr(192, calldataload(add(oc, {at}))) "
                   f"bad := or(bad, iszero(lt(r, {PX}))) mstore(add(row, {192 + 32 * c}), r) }}")
    return out


def text():
    tbl = "\n".join(f"            mstore({0x1000 + 32 * i}, {v})" for i, v in enumerate(TBL))
    return HEAD.substitute(tbl=tbl, rows="\n".join(rows()), offs=OFFS, pos=POS, z=Z, gam=GAM, noffs=t1shape.OFFS,
                           shift=SHIFT, g12=pow(7, (P - 1) >> 12, P), q=Q, w=W, w2=2 * W,
                           n=2 * W + K, qq=2 * Q)


if __name__ == "__main__":
    emit([(OUT, text())])
