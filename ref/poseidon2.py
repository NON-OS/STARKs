# NONOS Operating System (AGPL-3.0-or-later)
"""Poseidon2 over Goldilocks, width 8, x^7: Plonky3's Goldilocks instance
(stark8/src/poseidon2), with the constants of spec/poseidon2/constants.txt.

    python3 ref/poseidon2.py

checks the permutation, the compression and the empty tree against
spec/poseidon2/vectors.json. The pool's tree is binary over 4-lane digests:
node(l, r) = the first four lanes of perm(l || r), the zero leaf [0, 0, 0, 0],
and EMPTY_ROOT the empty tree's root at height 32."""

import json
import os
import sys

from field import P

SPEC = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "spec", "poseidon2")


def constants(path=os.path.join(SPEC, "constants.txt")):
    ext0, ext1, internal, diag = [[0] * 8 for _ in range(4)], [[0] * 8 for _ in range(4)], [0] * 22, [0] * 8
    for line in open(path):
        w = line.split()
        if w[0] in ("ext0", "ext1"):
            (ext0 if w[0] == "ext0" else ext1)[int(w[1])][int(w[2])] = int(w[3])
        elif w[0] == "int":
            internal[int(w[1])] = int(w[2])
        else:
            diag[int(w[1])] = int(w[2])
    return ext0, internal, ext1, diag


EXT0, INT, EXT1, DIAG = constants()


def m4(x):
    """The circulant with first row [2 3 1 1]."""
    return [(2 * x[0] + 3 * x[1] + x[2] + x[3]) % P, (x[0] + 2 * x[1] + 3 * x[2] + x[3]) % P,
            (x[0] + x[1] + 2 * x[2] + 3 * x[3]) % P, (3 * x[0] + x[1] + x[2] + 2 * x[3]) % P]


def external(s):
    a, b = m4(s[:4]), m4(s[4:])
    return [(a[i] + a[i] + b[i]) % P for i in range(4)] + [(b[i] + a[i] + b[i]) % P for i in range(4)]


def internal(s):
    t = sum(s) % P
    return [(x * d + t) % P for x, d in zip(s, DIAG)]


def permute(s):
    s = external(list(s))
    for rc in EXT0:
        s = external([pow((x + c) % P, 7, P) for x, c in zip(s, rc)])
    for rc in INT:
        s = internal([pow((s[0] + rc) % P, 7, P)] + s[1:])
    for rc in EXT1:
        s = external([pow((x + c) % P, 7, P) for x, c in zip(s, rc)])
    return s


def compress(l, r):
    return permute(list(l) + list(r))[:4]


def zeros(height):
    z = [[0, 0, 0, 0]]
    for _ in range(height):
        z.append(compress(z[-1], z[-1]))
    return z


def main():
    v = json.load(open(os.path.join(SPEC, "vectors.json")))
    ok = all(permute(c["in"]) == c["out"] for c in v["permute"])
    ok &= all(compress(c["l"], c["r"]) == c["out"] for c in v["compress"])
    z = zeros(32)
    ok &= z == v["zeros"] and z[32] == v["empty_root_height_32"]
    print("poseidon2 vectors agree" if ok else "poseidon2 vectors DIFFER")
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
