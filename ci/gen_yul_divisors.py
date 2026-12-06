# NONOS Operating System (AGPL-3.0-or-later)
"""The composition's divisors at z and H(z) in Yul, a measurement beside
divisors_inv1.vy, divisors_inv2.vy and divisors.vy: the same divisors and
the same halves, on ci/yulexpr.py's backend, with the same interfaces.

    python3 ci/gen_yul_divisors.py [--check]

Writes evm/src/T1Inverses1.sol, T1Inverses2.sol and T1Rest.sol; with
--check, exits 1 if any differs."""

import os

from gen_vyper_divisors import EXEMPT, G, N
from gen_yul_transitions import contract
from vygen import MASK, ROOT, emit, source, table
from yulexpr import P, YulCode

OUT = [os.path.join(ROOT, "evm", "src", f) for f in ("T1Inverses1.sol", "T1Inverses2.sol", "T1Rest.sol")]
PI = int(P, 16)


def points():
    """Each divisor's points: z^n - 1 (none), z - 1, then each row set's."""
    src = source()
    starts = table(src, "SET_START")
    pts = [(w >> (64 * i)) & MASK for w in table(src, "SET_POINTS") for i in range(4)]
    return [None, [1]] + [pts[starts[s]:starts[s + 1]] for s in range(len(starts) - 1)]


def minus(k, z, pt):
    return k.temp([f"addmod({k.y(z[0])}, {PI - pt}, {P})", k.y(z[1]), k.y(z[2])])


def inverses(h, lo, hi, divs):
    k = YulCode({"z": 4}, call=True)
    z = ["z[0]", "z[1]", "z[2]"]
    ds = []
    for d in divs[lo:hi]:
        if d is None:
            n = z
            for _ in range(12):
                n = k.mul(n, n)
            ds.append(k.sub(n, ["1", "0", "0"]))
            continue
        v = minus(k, z, d[0])
        for pt in d[1:]:
            v = k.mul(v, minus(k, z, pt))
        ds.append(v)
    vals = [e for v in k.inverse_all(ds) for e in v]
    return contract(f"T1Inverses{h}", f"The inverses of the composition's divisors {lo} to {hi - 1} at z",
                    "inverses(uint256[3] calldata)", f"uint256[{len(vals)}] memory", k, vals, "view")


def rest(half, count):
    # Calldata: z (3), tz (153), acc (3), sets (126), pw (3), inv1, inv2 (66 each).
    k = YulCode({"z": 4, "tz": 100, "acc": 4996, "sets": 5092, "pw": 9124, "inv1": 9220,
                 "inv2": 9220 + 32 * 3 * half})
    z = ["z[0]", "z[1]", "z[2]"]
    inv = lambda i: [f"inv1[{3 * i + c}]" if i < half else f"inv2[{3 * (i - half) + c}]" for c in range(3)]  # noqa: E731
    h = ["acc[0]", "acc[1]", "acc[2]"]
    for i in range(N - EXEMPT, N):
        h = k.mul(h, minus(k, z, pow(G, i, PI)))
    h = k.mul(h, inv(0))
    for s in range(count - 2):
        h = k.add(h, k.mul([f"sets[{3 * s + c}]" for c in range(3)], inv(2 + s)))
    b = k.mul(k.mul(["pw[0]", "pw[1]", "pw[2]"], ["tz[150]", "tz[151]", "tz[152]"]), inv(1))
    vals = [k.y(e) for e in k.add(h, b)]
    return contract("T1Rest", "H(z) from the transitions' batch, the row sets' sums and the inverses",
                    "rest(uint256[3] calldata, uint256[153] calldata, uint256[3] calldata, uint256[126] calldata, "
                    f"uint256[3] calldata, uint256[{3 * half}] calldata, uint256[{3 * (count - half)}] calldata)",
                    "uint256[3] memory", k, vals)


def text():
    divs = points()
    count = len(divs)
    half = count // 2
    return inverses(1, 0, half, divs), inverses(2, half, count, divs), rest(half, count)


if __name__ == "__main__":
    emit(list(zip(OUT, text())))
