# NONOS Operating System (AGPL-3.0-or-later)
"""What the straight-line Vyper generators share: reading air8's tables from
evm/vyper/transfer_rules.vy, the batch inversion on scalar locals, and
writing the contracts or checking them (--check exits 1 on a difference)."""

import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(ROOT, "evm", "vyper", "transfer_rules.vy")
P = 18446744069414584321
MASK = 2**64 - 1


def source():
    return open(SRC).read()


def table(src, name):
    """A constant array's words."""
    body = re.search(name + r": constant\(uint256\[\d+\]\) = \[(.*?)\]", src, re.S).group(1)
    return [int(x, 0) for x in body.replace("\n", "").split(",") if x.strip()]


def scalar(src, name):
    return int(re.search(name + r": constant\(uint256\) = (\d+)", src).group(1))


def batch_inverse(ks, store):
    """Inverts d{k} for k in ks with one inv3: prefix products p{k}, the
    inverse of their product, then back. store(k) is where 1 / d{k} goes; the
    locals r and e must be declared."""
    out = []
    for k in ks:
        out += [f"    p{k}_{c}: uint256 = r{c}" for c in range(3)]
        out.append(f"    r0, r1, r2 = f3.mul3(r0, r1, r2, d{k}_0, d{k}_1, d{k}_2)")
    out.append("    r0, r1, r2 = f3.inv3(r0, r1, r2)")
    for k in reversed(ks):
        out += [f"    e{c} = d{k}_{c}" for c in range(3)]
        out.append(f"    {store(k)} = f3.mul3(p{k}_0, p{k}_1, p{k}_2, r0, r1, r2)")
        out.append("    r0, r1, r2 = f3.mul3(r0, r1, r2, e0, e1, e2)")
    return out


def emit(pairs):
    """Writes each (path, text), or with --check exits 1 if any differs."""
    if "--check" in sys.argv:
        sys.exit(0 if all(os.path.exists(p) and open(p).read() == t for p, t in pairs) else 1)
    for p, t in pairs:
        open(p, "w").write(t)
