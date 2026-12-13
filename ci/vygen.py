# NONOS Operating System (AGPL-3.0-or-later)
"""What the straight-line Vyper generators share: reading air8's tables from
evm/vyper/transfer_rules.vy, the batch inversion on scalar locals, and
writing the contracts or checking them (--check exits 1 on a difference)."""

import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
# The transfer set the T1 generators write: t1 (25-byte Keccak digests) by
# default, t2 (35-byte Keccak35 digests and transcript) with NONOS_SET=t2,
# whose contracts and files are named T2 in place of T1.
SET = os.environ.get("NONOS_SET", "t1")
WIDE = SET == "t2"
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


def renamed(path, text):
    """A T1 file and its text as the current set names them."""
    if SET == "t1":
        return path, text
    d, b = os.path.split(path)
    b = re.sub(r"T1(?=[A-Z])", "T2", b).replace("t1_", "t2_")
    text = re.sub(r"\bT1(?=[A-Z_ ])", "T2", text).replace("t1_consts", "t2_consts").replace("spec/t1", "spec/t2")
    return os.path.join(d, b), text


def emit(pairs):
    """Writes each (path, text), or with --check exits 1 if any differs."""
    pairs = [renamed(p, t) for p, t in pairs]
    if "--check" in sys.argv:
        sys.exit(0 if all(os.path.exists(p) and open(p).read() == t for p, t in pairs) else 1)
    for p, t in pairs:
        open(p, "w").write(t)
