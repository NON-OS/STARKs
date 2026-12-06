# NONOS Operating System (AGPL-3.0-or-later)
"""Straight-line Vyper for the transfer's periodic columns at z, from the
barycentric tables air8 emits (evm/vyper/transfer_rules.vy: PER_SLOTS and
PER_TERMS). Every operand is a scalar local or a literal, so no array is
indexed at run time.

    python3 ci/gen_vyper_periodic.py [--check]

Writes evm/vyper/periodic_at.vy; with --check, exits 1 if it differs."""

import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(ROOT, "evm", "vyper", "transfer_rules.vy")
OUT = os.path.join(ROOT, "evm", "vyper", "periodic_at.vy")
MASK = 2**64 - 1
HEAD = '''# pragma version 0.4.3
# SPDX-License-Identifier: AGPL-3.0-or-later
# NONOS Operating System
"""
@title The transfer AIR's periodic columns at z (generated)
@notice Written by ci/gen_vyper_periodic.py from transfer_rules.vy. Column c
        of period m is (z^n - 1) sum c_i / (y - w_m^i), y = z^(n/m), over its
        nonzero values. Every y - w_m^i is nonzero while z^n != 1, which the
        caller requires; z must be canonical: f3 is unchecked.
"""

import f3

P: constant(uint256) = 18446744069414584321


@external
@view
def periodic(z: uint256[3]) -> uint256[42]:
    y0: uint256 = z[0]
    y1: uint256 = z[1]
    y2: uint256 = z[2]
    for _: uint256 in range(6):
        y0, y1, y2 = f3.mul3(y0, y1, y2, y0, y1, y2)
    x0: uint256 = 0
    x1: uint256 = 0
    x2: uint256 = 0
    x0, x1, x2 = f3.mul3(y0, y1, y2, y0, y1, y2)
    n0: uint256 = y0
    n1: uint256 = y1
    n2: uint256 = y2
    for _: uint256 in range(6):
        n0, n1, n2 = f3.mul3(n0, n1, n2, n0, n1, n2)
    n0 = (n0 + P - 1) % P
    r0: uint256 = 1
    r1: uint256 = 0
    r2: uint256 = 0
    e0: uint256 = 0
    e1: uint256 = 0
    e2: uint256 = 0
'''


def table(src, name):
    body = re.search(name + r": constant\(uint256\[\d+\]\) = \[(.*?)\]", src, re.S).group(1)
    return [int(x, 0) for x in body.replace("\n", "").split(",") if x.strip()]


def text():
    src = open(SRC).read()
    slots = table(src, "PER_SLOTS")
    n = int(re.search(r"PER_TERMS_N: constant\(uint256\) = (\d+)", src).group(1))
    terms = [(w >> (80 * i)) & (2**80 - 1) for w in table(src, "PER_TERMS") for i in range(3)][:n]
    cols = 1 + max(t >> 72 for t in terms)
    out = []
    # x is z^128, y is z^64; d_k = its point minus w, p_k the prefix product.
    for k, s in enumerate(slots):
        v = "y" if s >> 64 else "x"
        out.append(f"    d{k}_0: uint256 = ({v}0 + {P - (s & MASK)}) % P")
        out.append(f"    d{k}_1: uint256 = {v}1")
        out.append(f"    d{k}_2: uint256 = {v}2")
        out += [f"    p{k}_{c}: uint256 = r{c}" for c in range(3)]
        out.append(f"    r0, r1, r2 = f3.mul3(r0, r1, r2, d{k}_0, d{k}_1, d{k}_2)")
    out.append("    r0, r1, r2 = f3.inv3(r0, r1, r2)")
    for k in reversed(range(len(slots))):
        out += [f"    e{c} = d{k}_{c}" for c in range(3)]
        out.append(f"    d{k}_0, d{k}_1, d{k}_2 = f3.mul3(p{k}_0, p{k}_1, p{k}_2, r0, r1, r2)")
        out.append("    r0, r1, r2 = f3.mul3(r0, r1, r2, e0, e1, e2)")
    out.append("    # Bound: c_i and each inverse below p: products below 2^128, a column's")
    out.append("    # sum of at most 64 below 2^134.")
    out += [f"    a{c}_{j}: uint256 = 0" for c in range(cols) for j in range(3)]
    for t in terms:
        cv, k, c = t & MASK, (t >> 64) & 255, t >> 72
        out += [f"    a{c}_{j} = unsafe_add(a{c}_{j}, unsafe_mul({cv}, d{k}_{j}))" for j in range(3)]
    out.append(f"    o: uint256[{3 * cols}] = empty(uint256[{3 * cols}])")
    for c in range(cols):
        out.append(f"    o[{3 * c}], o[{3 * c + 1}], o[{3 * c + 2}] = "
                   f"f3.mul3(n0, n1, n2, a{c}_0 % P, a{c}_1 % P, a{c}_2 % P)")
    out.append("    return o")
    return HEAD + "\n".join(out) + "\n"


P = 18446744069414584321


def main():
    t = text()
    if "--check" in sys.argv:
        sys.exit(0 if os.path.exists(OUT) and open(OUT).read() == t else 1)
    open(OUT, "w").write(t)


if __name__ == "__main__":
    main()
