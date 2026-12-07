# NONOS Operating System (AGPL-3.0-or-later)
"""The transfer AIR's periodic columns at z in Yul, a measurement beside
periodic_at.vy: the same barycentric terms (ci/gen_vyper_periodic.py's
tables) on ci/yulexpr.py's backend, with the same interface.

    python3 ci/gen_yul_periodic.py [--check]

Writes evm/src/T1Periodic.sol; with --check, exits 1 if it differs."""

import os

from t1shape import LOG_N
from gen_yul_transitions import contract
from vygen import MASK, ROOT, emit, scalar, source, table
from yulexpr import P, YulCode

OUT = os.path.join(ROOT, "evm", "src", "T1Periodic.sol")
# Extension products inline before the rest go by a call to MUL3: as many
# as the 24,576-byte code limit allows.
INLINE = 114


def text():
    src = source()
    slots = table(src, "PER_SLOTS")
    n = scalar(src, "PER_TERMS_N")
    terms = [(w >> (80 * i)) & (2**80 - 1) for w in table(src, "PER_TERMS") for i in range(3)][:n]
    cols = 1 + max(t >> 72 for t in terms)
    k = YulCode({"z": 4}, call=True, inline=INLINE)
    y = ["z[0]", "z[1]", "z[2]"]
    for _ in range(LOG_N - 6):
        y = k.mul(y, y)
    x = k.mul(y, y)
    zn = y
    for _ in range(6):
        zn = k.mul(zn, zn)
    zn = k.sub(zn, ["1", "0", "0"])
    # y is z^(n/64), x is z^(n/32); the point of each slot minus w, inverted in one batch.
    ds = [k.temp([f"addmod({(y if s >> 64 else x)[0]}, {int(P, 16) - (s & MASK)}, {P})",
                  (y if s >> 64 else x)[1], (y if s >> 64 else x)[2]]) for s in slots]
    inv = k.inverse_all(ds)
    # Each column's coordinate as one sum of its terms, reduced once: at most
    # 64 products below 2^128 each.
    sums = [[None] * 3 for _ in range(cols)]
    for t in terms:
        cv, s, c = t & MASK, (t >> 64) & 255, t >> 72
        for j in range(3):
            m = f"mul({cv}, {inv[s][j]})"
            sums[c][j] = m if sums[c][j] is None else f"add({sums[c][j]}, {m})"
    acc = [k.temp([f"mod({e}, {P})" for e in col]) for col in sums]
    vals = [e for c in range(cols) for e in k.mul(zn, acc[c])]
    return contract("T1Periodic", "The transfer AIR's 14 periodic columns at z, barycentric",
                    "periodic(uint256[3] calldata)", "uint256[42] memory", k, vals, "view")


if __name__ == "__main__":
    emit([(OUT, text())])
