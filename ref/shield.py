# NONOS Operating System (AGPL-3.0-or-later)
"""The note scheme's hashes (docs/02-statements.md, section 2.2;
air8/src/shield/hash.rs), for a wallet to match byte for byte.

    python3 ref/shield.py

checks them against spec/shield/vectors.json."""

import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from poseidon2 import compress, permute  # noqa: E402

CM, NF, NF_DUMMY, NK, PK, T = 1, 2, 3, 4, 5, 6
SPEC = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "spec", "shield")


def sponge(tag, x):
    """Lane 6 the tag, lane 7 the length; lanes 0..3 overwritten by each
    chunk of four (the last zero-padded), a permutation after each."""
    s = [0] * 6 + [tag, len(x)]
    for i in range(0, len(x), 4):
        chunk = list(x[i:i + 4]) + [0] * (4 - len(x[i:i + 4]))
        s = permute(chunk + s[4:])
    return s[:4]


def node(l, r):
    return compress(l, r)


def nk(sk):
    return sponge(NK, sk)


def pk(nk_):
    return sponge(PK, nk_)


def tag(pk_, r):
    """A note's owner tag, compress(pk, [r0, r1, r2, T]): four lanes, r three
    lanes fresh for each note."""
    return compress(list(pk_), list(r) + [T])


def cm(t, v, asset):
    """compress(t, [v, a0, a1, a2 + CM 2^48]); asset: the address's three
    limbs (56, 56, 48 bits, low first), zero for ETH."""
    a0, a1, a2 = asset
    return compress(list(t), [v, a0, a1, a2 + (CM << 48)])


def nf(nk_, cm_, pos):
    return sponge(NF, list(nk_) + list(cm_) + [pos])


def nf_dummy(seed):
    return sponge(NF_DUMMY, list(seed) + [0] * 5)


def main():
    v = json.load(open(os.path.join(SPEC, "vectors.json")))
    ok = True
    for c in v["notes"]:
        k = nk(c["sk"])
        p = pk(k)
        t = tag(p, c["r"])
        m = cm(t, c["v"], c["asset"])
        ok &= [k, p, t, m, nf(k, m, c["pos"])] == [c["nk"], c["pk"], c["t"], c["cm"], c["nf"]]
    ok &= all(nf_dummy(c["seed"]) == c["nf"] for c in v["dummies"])
    print("shield vectors agree" if ok else "shield vectors DIFFER")
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
