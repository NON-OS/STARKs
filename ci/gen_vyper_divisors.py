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
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(ROOT, "evm", "vyper", "transfer_rules.vy")
OUT = os.path.join(ROOT, "evm", "vyper", "divisors.vy")
OUT_INV = [os.path.join(ROOT, "evm", "vyper", f"divisors_inv{h}.vy") for h in (1, 2)]
P = 18446744069414584321
G = 17492915097719143606  # a generator of the 2^12 roots of unity
N, Q = 4096, 26
EXEMPT = 2 * Q + 3  # the last rows, where the transitions are not enforced
INV_HEAD = '''# pragma version 0.4.3
# SPDX-License-Identifier: AGPL-3.0-or-later
# NONOS Operating System
"""
@title The inverses of the transfer composition's divisors at z, {h} of 2
@notice Written by ci/gen_vyper_divisors.py from transfer_rules.vy. The
        divisors are z^n - 1, z - 1, then Z_S(z) for each row set; this
        contract inverts divisors {lo} to {hi} in one batch.
        z must be canonical with z^n != 1, which the caller checks: f3 is
        unchecked.
"""

import f3

P: constant(uint256) = 18446744069414584321


@external
@view
def inverses(z: uint256[3]) -> uint256[{w}]:
    z0: uint256 = z[0]
    z1: uint256 = z[1]
    z2: uint256 = z[2]
    n0: uint256 = z0
    n1: uint256 = z1
    n2: uint256 = z2
    for _: uint256 in range(12):
        n0, n1, n2 = f3.mul3(n0, n1, n2, n0, n1, n2)
    r0: uint256 = 1
    r1: uint256 = 0
    r2: uint256 = 0
    e0: uint256 = 0
    e1: uint256 = 0
    e2: uint256 = 0
'''
HEAD = '''# pragma version 0.4.3
# SPDX-License-Identifier: AGPL-3.0-or-later
# NONOS Operating System
"""
@title The transfer composition at z, assembled (generated)
@notice Written by ci/gen_vyper_divisors.py. H(z) from the transitions'
        batch acc, the row sets' sums, the power of alpha after them, the
        boundary column's claim tz[50] and the inverses divisors_inv1.vy
        and divisors_inv2.vy give, in that order: acc Z_exempt(z) / (z^n - 1), each set's sum over Z_S(z),
        alpha^k tz[50] / (z - 1). Inputs must be canonical: f3 is unchecked.
"""

import f3

P: constant(uint256) = 18446744069414584321
G: constant(uint256) = {g}


@external
@view
def rest(z: uint256[3], tz: uint256[153], acc: uint256[3], sets: uint256[126], pw: uint256[3], inv: uint256[{w}]) -> uint256[3]:
    # Z_exempt(z) over the last {e} rows, the points g^i by a running product.
    h0: uint256 = acc[0]
    h1: uint256 = acc[1]
    h2: uint256 = acc[2]
    gi: uint256 = {g0}
    for _: uint256 in range({e}):
        h0, h1, h2 = f3.mul3(h0, h1, h2, (z[0] + P - gi) % P, z[1], z[2])
        gi = gi * G % P
    h0, h1, h2 = f3.mul3(h0, h1, h2, inv[0], inv[1], inv[2])
    # Bound: at most 44 values below p summed: below 2^70.
    u0: uint256 = 0
    u1: uint256 = 0
    u2: uint256 = 0
'''


def table(src, name):
    body = re.search(name + r": constant\(uint256\[\d+\]\) = \[(.*?)\]", src, re.S).group(1)
    return [int(x, 0) for x in body.replace("\n", "").split(",") if x.strip()]


def inverses(h, lo, hi, divs):
    """Contract h: divisors lo to hi - 1, each built from z, then inverted."""
    out = []
    for k in range(lo, hi):
        first, rest = divs[k]
        out += [f"    d{k}_0: uint256 = {first}", f"    d{k}_1: uint256 = {'n1' if k == 0 else 'z1'}",
                f"    d{k}_2: uint256 = {'n2' if k == 0 else 'z2'}"]
        for p in rest:
            out.append(f"    d{k}_0, d{k}_1, d{k}_2 = f3.mul3(d{k}_0, d{k}_1, d{k}_2, (z0 + {P - p}) % P, z1, z2)")
    for k in range(lo, hi):
        out += [f"    p{k}_{c}: uint256 = r{c}" for c in range(3)]
        out.append(f"    r0, r1, r2 = f3.mul3(r0, r1, r2, d{k}_0, d{k}_1, d{k}_2)")
    out.append("    r0, r1, r2 = f3.inv3(r0, r1, r2)")
    w = 3 * (hi - lo)
    out.append(f"    o: uint256[{w}] = empty(uint256[{w}])")
    for k in reversed(range(lo, hi)):
        j = 3 * (k - lo)
        out += [f"    e{c} = d{k}_{c}" for c in range(3)]
        out.append(f"    o[{j}], o[{j + 1}], o[{j + 2}] = f3.mul3(p{k}_0, p{k}_1, p{k}_2, r0, r1, r2)")
        out.append("    r0, r1, r2 = f3.mul3(r0, r1, r2, e0, e1, e2)")
    out.append("    return o")
    return INV_HEAD.format(w=w, h=h, lo=lo, hi=hi - 1) + "\n".join(out) + "\n"


def text():
    src = open(SRC).read()
    starts = table(src, "SET_START")
    pts = [(w >> (64 * i)) & (2**64 - 1) for w in table(src, "SET_POINTS") for i in range(4)]
    count = len(starts) + 1
    # Each divisor as its first factor's first coordinate and the points of
    # the factors after it: z^n - 1, z - 1, then Z_S(z).
    divs = [("(n0 + P - 1) % P", []), (f"(z0 + {P - 1}) % P", [])]
    for s in range(len(starts) - 1):
        row = pts[starts[s]:starts[s + 1]]
        divs.append((f"(z0 + {P - row[0]}) % P", row[1:]))
    half = count // 2
    invs = [inverses(1, 0, half, divs), inverses(2, half, count, divs)]
    first = N - EXEMPT
    out = []
    for s in range(len(starts) - 1):
        k = 3 * (2 + s)
        out.append(f"    u0, u1, u2 = f3.mul3(sets[{3 * s}], sets[{3 * s + 1}], sets[{3 * s + 2}], inv[{k}], inv[{k + 1}], inv[{k + 2}])")
        out += [f"    h{c} = unsafe_add(h{c}, u{c})" for c in range(3)]
    out.append("    u0, u1, u2 = f3.mul3(pw[0], pw[1], pw[2], tz[150], tz[151], tz[152])")
    out.append("    u0, u1, u2 = f3.mul3(u0, u1, u2, inv[3], inv[4], inv[5])")
    out.append("    return [unsafe_add(h0, u0) % P, unsafe_add(h1, u1) % P, unsafe_add(h2, u2) % P]")
    rest = HEAD.format(g=G, g0=pow(G, first, P), e=EXEMPT, w=3 * count) + "\n".join(out) + "\n"
    return invs + [rest]


def main():
    pairs = list(zip(OUT_INV + [OUT], text()))
    if "--check" in sys.argv:
        sys.exit(0 if all(os.path.exists(p) and open(p).read() == t for p, t in pairs) else 1)
    for p, t in pairs:
        open(p, "w").write(t)


if __name__ == "__main__":
    main()
