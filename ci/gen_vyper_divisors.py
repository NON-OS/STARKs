# NONOS Operating System (AGPL-3.0-or-later)
"""Straight-line Vyper for the transfer composition's divisors at z and H(z),
from the row sets air8 emits (evm/vyper/transfer_rules.vy: SET_START and
SET_POINTS). Every point is a literal and every operand a scalar local.

    python3 ci/gen_vyper_divisors.py [--check]

Writes evm/vyper/divisors_inv1.vy and divisors_inv2.vy (the inverses of
z^n - 1, z - 1 and each Z_S(z), each half in one batch) and divisors.vy
(H(z) from them): three contracts for the size limit. With --check, exits 1
if any differs."""

import os

from t1shape import LOG_N, N, Q, SETS
from vyd import HEAD, INV_HEAD
from vygen import MASK, P, ROOT, batch_inverse, emit, source, table

OUT = [os.path.join(ROOT, "evm", "vyper", f) for f in ("divisors_inv1.vy", "divisors_inv2.vy", "divisors.vy")]
G = pow(7, (P - 1) >> LOG_N, P)  # a generator of the 2^LOG_N roots of unity
EXEMPT = 2 * Q + 3  # the last rows, where the transitions are not enforced
def coeffs(pts):
    """The coefficients of prod (X - pt) over pts, mod p, constant first."""
    c = [1]
    for pt in pts:
        c = [((c[i - 1] if i else 0) - pt * (c[i] if i < len(c) else 0)) % P for i in range(len(c) + 1)]
    return c


def inverses(h, lo, hi, divs):
    """Contract h: divisors lo to hi - 1, then inverted. A row set's divisor
    prod (z - pt) is sum c_k z^k with c_k in F_p: z's powers once, as scalar
    locals, then three lazy sums of base-by-extension products each (every
    product below 2^128, at most 62 of them below 2^134)."""
    out = []
    top = max(len(d[1]) for d in divs[lo:hi])
    if top:
        out += [f"    zp1_{c}: uint256 = z{c}" for c in range(3)]
    for i in range(2, top + 1):
        out.append(f"    zp{i}_0: uint256 = 0")
        out.append(f"    zp{i}_1: uint256 = 0")
        out.append(f"    zp{i}_2: uint256 = 0")
        out.append(f"    zp{i}_0, zp{i}_1, zp{i}_2 = f3.mul3(zp{i - 1}_0, zp{i - 1}_1, zp{i - 1}_2, z0, z1, z2)")
    for k in range(lo, hi):
        first, pts = divs[k]
        if not pts:
            out += [f"    d{k}_0: uint256 = {first}", f"    d{k}_1: uint256 = {'n1' if k == 0 else 'z1'}",
                    f"    d{k}_2: uint256 = {'n2' if k == 0 else 'z2'}"]
            continue
        c = coeffs(pts)
        for co in range(3):
            terms = [f"unsafe_mul({ck}, zp{i}_{co})" for i, ck in enumerate(c) if i and ck]
            if co == 0 and c[0]:
                terms.insert(0, str(c[0]))
            e = terms[0]
            for t in terms[1:]:
                e = f"unsafe_add({e}, {t})"
            out.append(f"    d{k}_{co}: uint256 = {e} % P")
    w = 3 * (hi - lo)
    out.append(f"    o: uint256[{w}] = empty(uint256[{w}])")
    j = lambda k: 3 * (k - lo)  # noqa: E731
    out += batch_inverse(list(range(lo, hi)), lambda k: f"o[{j(k)}], o[{j(k) + 1}], o[{j(k) + 2}]")
    out.append("    return o")
    return INV_HEAD.format(w=w, h=h, lo=lo, hi=hi - 1, logn=LOG_N) + "\n".join(out) + "\n"


def text():
    src = source()
    starts = table(src, "SET_START")
    pts = [(w >> (64 * i)) & MASK for w in table(src, "SET_POINTS") for i in range(4)]
    count = len(starts) + 1
    # Each divisor: z^n - 1 and z - 1 by their first coordinate, then each
    # row set by its points.
    divs = [("unsafe_add(n0, P - 1) % P", []), (f"unsafe_add(z0, {P - 1}) % P", [])]
    for s in range(len(starts) - 1):
        divs.append((None, pts[starts[s]:starts[s + 1]]))
    half = count // 2
    invs = [inverses(1, 0, half, divs), inverses(2, half, count, divs)]
    first = N - EXEMPT
    inv = lambda i: f"inv1[{i}]" if i < 3 * half else f"inv2[{i - 3 * half}]"  # noqa: E731
    out = []
    for s in range(len(starts) - 1):
        k = 3 * (2 + s)
        out.append(f"    u0, u1, u2 = f3.mul3(sets[{3 * s}], sets[{3 * s + 1}], sets[{3 * s + 2}], {inv(k)}, {inv(k + 1)}, {inv(k + 2)})")
        out += [f"    h{c} = unsafe_add(h{c}, u{c})" for c in range(3)]
    out.append("    u0, u1, u2 = f3.mul3(pw[0], pw[1], pw[2], tz[150], tz[151], tz[152])")
    out.append("    u0, u1, u2 = f3.mul3(u0, u1, u2, inv1[3], inv1[4], inv1[5])")
    out.append("    return [unsafe_add(h0, u0) % P, unsafe_add(h1, u1) % P, unsafe_add(h2, u2) % P]")
    rest = HEAD.format(g=G, g0=pow(G, first, P), e=EXEMPT, h=3 * half, h2=3 * (count - half), s3=3 * SETS, count=count) + "\n".join(out) + "\n"
    return invs + [rest]


if __name__ == "__main__":
    emit(list(zip(OUT, text())))
