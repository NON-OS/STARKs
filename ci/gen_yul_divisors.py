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
from t1shape import LOG_N, SETS
from vygen import MASK, ROOT, emit, source, table
from yulexpr import P, YulCode

OUT = [os.path.join(ROOT, "evm", "src", f) for f in ("T1Inverses1.sol", "T1Inverses2.sol", "T1Rest.sol")]
PI = int(P, 16)
# The first half's extension products inline before the rest go by a call
# to MUL3: as many as the 24,576-byte code limit allows.
INLINE1 = 94


def points():
    """Each divisor's points: z^n - 1 (none), z - 1, then each row set's."""
    src = source()
    starts = table(src, "SET_START")
    pts = [(w >> (64 * i)) & MASK for w in table(src, "SET_POINTS") for i in range(4)]
    return [None, [1]] + [pts[starts[s]:starts[s + 1]] for s in range(len(starts) - 1)]


def minus(k, z, pt):
    return k.temp([f"addmod({k.y(z[0])}, {PI - pt}, {P})", k.y(z[1]), k.y(z[2])])


def coeffs(pts):
    """The coefficients of prod (X - pt) over pts, mod p, constant first."""
    c = [1]
    for pt in pts:
        c = [((c[i - 1] if i else 0) - pt * (c[i] if i < len(c) else 0)) % PI for i in range(len(c) + 1)]
    return c


def inverses(h, lo, hi, divs):
    """A row set's divisor is prod (z - pt) = sum c_k z^k with c_k in F_p: z's
    powers once, then each divisor three lazy sums of base-by-extension
    products (each below 2^128, at most 62 of them below 2^134)."""
    # Products by a call to MUL3 where inline ones would pass the code limit
    # (the first half, after INLINE1 inline); the second half fits inline.
    k = YulCode({"z": 4}, call=h == 1, inline=INLINE1)
    z = ["z[0]", "z[1]", "z[2]"]
    top = max(len(d) for d in divs[lo:hi] if d)
    pw = [["1", "0", "0"], k.temp([k.y(e) for e in z])]
    for _ in range(2, top + 1):
        pw.append(k.temp([k.y(e) for e in k.mul(pw[-1], pw[1])]))
    ds = []
    for d in divs[lo:hi]:
        if d is None:
            n = z
            for _ in range(LOG_N):
                n = k.mul(n, n)
            ds.append(k.sub(n, ["1", "0", "0"]))
            continue
        c = coeffs(d)
        out = []
        for co in range(3):
            terms = [f"mul({ck}, {pw[i][co]})" for i, ck in enumerate(c) if ck and pw[i][co] != "0"]
            terms = [t.replace(f"mul({c[0]}, 1)", str(c[0])) for t in terms]
            e = terms[0] if terms else "0"
            for t in terms[1:]:
                e = f"add({e}, {t})"
            out.append(f"mod({e}, {P})")
        ds.append(k.temp(out))
    vals = [e for v in k.inverse_all(ds) for e in v]
    return contract(f"T1Inverses{h}", f"The inverses of the composition's divisors {lo} to {hi - 1} at z",
                    "inverses(uint256[3] calldata)", f"uint256[{len(vals)}] memory", k, vals, "view")


def rest(half, count):
    # Calldata: z (3), tz (153), acc (3), sets (3 a set), pw (3), inv1, inv2.
    pw = 5092 + 32 * 3 * SETS
    k = YulCode({"z": 4, "tz": 100, "acc": 4996, "sets": 5092, "pw": pw, "inv1": pw + 96,
                 "inv2": pw + 96 + 32 * 3 * half})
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
                    f"rest(uint256[3] calldata, uint256[153] calldata, uint256[3] calldata, uint256[{3 * SETS}] calldata, "
                    f"uint256[3] calldata, uint256[{3 * half}] calldata, uint256[{3 * (count - half)}] calldata)",
                    "uint256[3] memory", k, vals)


def text():
    divs = points()
    count = len(divs)
    half = count // 2
    return inverses(1, 0, half, divs), inverses(2, half, count, divs), rest(half, count)


if __name__ == "__main__":
    emit(list(zip(OUT, text())))
