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
# Scratch packed past the output array (0x80, 3 Q words): the twiddle tables, A
# and B, the rows (288 bytes a query), the norms and prefix products (one
# word each a point a query), the adjugates (three), the modexp call, y's
# parts (six words each point).
TBL0 = 0x80 + 96 * Q
AB = TBL0 + 32 * len(TBL)
ROWS = AB + 192
NORM = ROWS + 288 * Q
ADJ = NORM + 64 * Q
RUN = ADJ + 192 * Q
MX = RUN + 64 * Q
YH = MX + 192
# Trace values summed a block at a time (rows()).
BLOCK = 5


def gam(i, c):
    return f"calldataload({GAM + 32 * (3 * i + c)})"


def tree(op, terms):
    """Yul combining terms pairwise with op, as a balanced tree."""
    while len(terms) > 1:
        terms = [f"{op}({terms[k]}, {terms[k + 1]})" if k + 1 < len(terms) else terms[k]
                 for k in range(0, len(terms), 2)]
    return terms[0]


def acc3(acc, a, b):
    """Yul adding a b in F_p[X]/(X^3 - 2) to acc, unreduced: each coordinate
    of a product of canonical values is below 2^131."""
    (a0, a1, a2), (b0, b1, b2) = a, b
    return (f"{acc[0]} := add({acc[0]}, add(mul({a0}, {b0}), shl(1, add(mul({a1}, {b2}), mul({a2}, {b1}))))) "
            f"{acc[1]} := add({acc[1]}, add(add(mul({a0}, {b1}), mul({a1}, {b0})), shl(1, mul({a2}, {b2})))) "
            f"{acc[2]} := add({acc[2]}, add(add(mul({a0}, {b2}), mul({a1}, {b1})), mul({a2}, {b0})))")


# Where the gammas at gz start: after delta when the set pairs them (T1 and T2), else
# the gammas at z serve both points.
GZ = W + K + 1 if t1shape.PAIRS else 0


def claims():
    """The claims, canonical: A = sum gamma_i tz_i + sum gamma_(w+j) cz_j and
    B = sum gamma_(GZ+i) tgz_i, unreduced (110
    terms below 2^138), stored reduced at AB. Three loops, tz's and cz's
    into A and tgz's into B, each stepping a claim pointer and a gamma
    pointer, so none branches or indexes."""
    pad, out = " " * 16, []
    for acc, first, gfirst, n in ((("a0", "a1", "a2"), 0, 0, W), (("a0", "a1", "a2"), 2 * W, W, K),
                                  (("b0", "b1", "b2"), W, GZ, W)):
        out.append(f"{pad}for {{ let at := add(base, {t1shape.AT['TRACE_Z'] + 24 * first}) let g := {GAM + 96 * gfirst} }} "
                   f"lt(g, {GAM + 96 * (gfirst + n)}) {{ at := add(at, 24) g := add(g, 96) }} {{")
        out.append(f"{pad}    let c0 := shr(192, calldataload(at)) let c1 := shr(192, calldataload(add(at, 8))) "
                   f"let c2 := shr(192, calldataload(add(at, 16)))")
        out.append(f"{pad}    bad := or(bad, or(or(gt(c0, {P - 1}), gt(c1, {P - 1})), gt(c2, {P - 1})))")
        out.append(f"{pad}    let g0 := calldataload(g) let g1 := calldataload(add(g, 32)) let g2 := calldataload(add(g, 64))")
        out.append(f"{pad}    " + acc3(acc, ("g0", "g1", "g2"), ("c0", "c1", "c2")))
        out.append(f"{pad}}}")
    return out


def rows():
    """Per query k at trace leaf o and composition leaf oc: x = sum gamma_i
    v_i, y = sum gamma_(w+i) v_i over the trace row, x += sum gamma_(2w+j)
    h_j over the chunks; stores x, y and R at ROWS + 288 k."""
    pad, out = " " * 16, []
    # BLOCK values a block: one assignment a coordinate and one range check
    # a block, not one a value. More than five runs out of stack slots.
    for acc, g0 in ((("x0", "x1", "x2"), 0),) + (((("y0", "y1", "y2"), GZ),) if GZ else ()):
        for b0 in range(0, W, BLOCK):
            ix = list(range(b0, min(b0 + BLOCK, W)))
            out.append(f"{pad}{{ " + " ".join(f"let v{n} := shr(192, calldataload(add(o, {16 + 8 * i})))"
                                              for n, i in enumerate(ix)))
            out.append(f"{pad}  bad := or(bad, {tree('or', [f'gt(v{n}, {P - 1})' for n in range(len(ix))])})")
            for c in range(3):
                s = f"mul({gam(g0 + ix[-1], c)}, v{len(ix) - 1})"
                for n in reversed(range(len(ix) - 1)):
                    s = f"add(mul({gam(g0 + ix[n], c)}, v{n}), {s})"
                out.append(f"{pad}  {acc[c]} := add({acc[c]}, {s})")
            out[-1] += " }"
    if GZ:
        # The gammas at gz are their own: y is the row summed against them.
        out.append(f"{pad}x0 := mod(x0, {PX}) x1 := mod(x1, {PX}) x2 := mod(x2, {PX}) "
                   f"y0 := mod(y0, {PX}) y1 := mod(y1, {PX}) y2 := mod(y2, {PX})")
    else:
        # The sum of a row serves both points (docs/01, section 1.4): y is x before the chunks.
        out.append(f"{pad}x0 := mod(x0, {PX}) x1 := mod(x1, {PX}) x2 := mod(x2, {PX}) y0 := x0 y1 := x1 y2 := x2")
    for j in range(K):
        out.append(f"{pad}{{ let h0 := shr(192, calldataload(add(oc, {16 + 24 * j}))) "
                   f"let h1 := shr(192, calldataload(add(oc, {24 + 24 * j}))) "
                   f"let h2 := shr(192, calldataload(add(oc, {32 + 24 * j})))")
        out.append(f"{pad}  bad := or(bad, iszero(and(and(lt(h0, {PX}), lt(h1, {PX})), lt(h2, {PX}))))")
        out.append(f"{pad}  " + acc3(("x0", "x1", "x2"), [gam(W + j, c) for c in range(3)], ("h0", "h1", "h2")) + " }")
    out.append(f"{pad}let row := add({ROWS}, mul(288, k))")
    out.append(f"{pad}mstore(row, mod(x0, {PX})) mstore(add(row, 32), mod(x1, {PX})) "
               f"mstore(add(row, 64), mod(x2, {PX}))")
    out.append(f"{pad}mstore(add(row, 96), mod(y0, {PX})) mstore(add(row, 128), mod(y1, {PX})) "
               f"mstore(add(row, 160), mod(y2, {PX}))")
    for c in range(3):
        at = 16 + 24 * K + 8 * c
        out.append(f"{pad}{{ let r := shr(192, calldataload(add(oc, {at}))) "
                   f"bad := or(bad, iszero(lt(r, {PX}))) mstore(add(row, {192 + 32 * c}), r) }}")
    return out


def inv():
    """Per query at x, for y = z and gz (h = 0, 1): d = x - y0, adj(x - y)
    and N(x - y), from y's parts at YH + 192 h; N's running product
    (Montgomery's trick) in run."""
    pad, out = " " * 20, []
    for h in range(2):
        yh = YH + 192 * h
        y = lambda n: f"mload({yh + 32 * n})"
        out += [f"{pad}{{",
                f"{pad}    let d := addmod(x, sub({PX}, {y(0)}), {PX})",
                f"{pad}    let e0 := addmod(mulmod(d, d, {PX}), {y(3)}, {PX})",
                f"{pad}    let e1 := addmod({y(4)}, mulmod(d, {y(1)}, {PX}), {PX})",
                f"{pad}    let e2 := addmod({y(5)}, mulmod(d, {y(2)}, {PX}), {PX})",
                f"{pad}    let n := addmod(mulmod(d, e0, {PX}), sub({PX}, mulmod(2, addmod(mulmod({y(1)}, e2, {PX}), "
                f"mulmod({y(2)}, e1, {PX}), {PX}), {PX})), {PX})",
                f"{pad}    let i := add(shl(1, k), {h})",
                f"{pad}    mstore(add({NORM}, shl(5, i)), n)",
                f"{pad}    mstore(add({RUN}, shl(5, i)), run)",
                f"{pad}    let c := add({ADJ}, mul(96, i))",
                f"{pad}    mstore(c, e0) mstore(add(c, 32), e1) mstore(add(c, 64), e2)",
                f"{pad}    run := mulmod(run, n, {PX})",
                f"{pad}}}"]
    return out


def text():
    tbl = "\n".join(f"            mstore({TBL0 + 32 * i}, {v})" for i, v in enumerate(TBL))
    lay = dict(tbl0=hex(TBL0), ab=hex(AB), rowsm=hex(ROWS), norm=hex(NORM), norm1=hex(NORM + 32), adj=hex(ADJ),
               run=hex(RUN), mx=hex(MX), yh=hex(YH), **{f"ab{i}": hex(AB + 32 * i) for i in range(1, 6)},
               **{f"mx{i}": hex(MX + 32 * i) for i in range(1, 6)})
    # The batch inversion's way back, last norm first, straight-line.
    back = "\n".join(f"                {{ let n := mload({NORM + 32 * i}) "
                     f"mstore({NORM + 32 * i}, mulmod(mload({RUN + 32 * i}), inv, {PX})) inv := mulmod(inv, n, {PX}) }}"
                     for i in reversed(range(2 * Q)))
    return HEAD.substitute(**lay, nes=3 * Q, esb=96 * Q, back=back, tbl=tbl, inv="\n".join(inv()), rows="\n".join(rows()), claims="\n".join(claims()), offs=OFFS, pos=POS, z=Z, gam=GAM, noffs=t1shape.OFFS,
                           shift=SHIFT, delta=GAM + 96 * (W + K), ngam=3 * t1shape.GAMMAS, gtrace=pow(7, (P - 1) >> t1shape.LOG_N, P), q=Q, w=W, w2=2 * W,
                           n=2 * W + K, qq=2 * Q)


if __name__ == "__main__":
    emit([(OUT, text())])
