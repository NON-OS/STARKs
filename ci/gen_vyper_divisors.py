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

from vyd import HEAD, INV_HEAD
from vygen import MASK, P, ROOT, batch_inverse, emit, source, table

OUT = [os.path.join(ROOT, "evm", "vyper", f) for f in ("divisors_inv1.vy", "divisors_inv2.vy", "divisors.vy")]
G = 17492915097719143606  # a generator of the 2^12 roots of unity
N, Q = 4096, 26
EXEMPT = 2 * Q + 3  # the last rows, where the transitions are not enforced
def inverses(h, lo, hi, divs):
    """Contract h: divisors lo to hi - 1, each built from z, then inverted."""
    out = []
    for k in range(lo, hi):
        first, rest = divs[k]
        out += [f"    d{k}_0: uint256 = {first}", f"    d{k}_1: uint256 = {'n1' if k == 0 else 'z1'}",
                f"    d{k}_2: uint256 = {'n2' if k == 0 else 'z2'}"]
        for p in rest:
            out.append(f"    d{k}_0, d{k}_1, d{k}_2 = f3.mul3(d{k}_0, d{k}_1, d{k}_2, unsafe_add(z0, {P - p}) % P, z1, z2)")
    w = 3 * (hi - lo)
    out.append(f"    o: uint256[{w}] = empty(uint256[{w}])")
    j = lambda k: 3 * (k - lo)  # noqa: E731
    out += batch_inverse(list(range(lo, hi)), lambda k: f"o[{j(k)}], o[{j(k) + 1}], o[{j(k) + 2}]")
    out.append("    return o")
    return INV_HEAD.format(w=w, h=h, lo=lo, hi=hi - 1) + "\n".join(out) + "\n"


def text():
    src = source()
    starts = table(src, "SET_START")
    pts = [(w >> (64 * i)) & MASK for w in table(src, "SET_POINTS") for i in range(4)]
    count = len(starts) + 1
    # Each divisor as its first factor's first coordinate and the points of
    # the factors after it: z^n - 1, z - 1, then Z_S(z).
    divs = [("unsafe_add(n0, P - 1) % P", []), (f"unsafe_add(z0, {P - 1}) % P", [])]
    for s in range(len(starts) - 1):
        row = pts[starts[s]:starts[s + 1]]
        divs.append((f"unsafe_add(z0, {P - row[0]}) % P", row[1:]))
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
    rest = HEAD.format(g=G, g0=pow(G, first, P), e=EXEMPT, h=3 * half) + "\n".join(out) + "\n"
    return invs + [rest]


if __name__ == "__main__":
    emit(list(zip(OUT, text())))
