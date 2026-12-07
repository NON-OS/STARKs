# NONOS Operating System (AGPL-3.0-or-later)
"""The proof-bytes sweep (docs/03, section 3.5): for each rate 2^-3 to 2^-6, query grind
20, 24, 26, 28 and 32, final degree 2^3 and 2^6, and digest width 25 and 32
bytes, the fewest queries that give 100 summed bits (t1_plan), and the
transfer proved at that set (t1_row, compact wire, four threads).

    python3 t1lab/sweep.py <release dir> [--json out.json]

Per point: proof bytes, the EIP-7623 floor of the verify call, the Yul
verifier's execution gas E as modelled from the T1 verifier's measured
per-unit costs (docs/06), the call's total, the prover's expected time on
four threads and its peak memory. A proof's bytes do not depend on its
grinds, so each point is proved with grinds of 0 and its grinding time
added at the measured Keccak rate; the bits are the planner's at the real
grinds. Commit and DEEP grinds stay at 20."""

import json
import os
import subprocess
import sys

RATE = 4 * 2.64e6          # Keccak calls a second on four threads (docs/07)
LOG_T = 12                 # the transfer's trace, 2^12 rows
HEAD_ZEROS = 1909          # zero bytes of the call around the proof and its padding (spec/t1)
HEAD_BYTES = 2180          # selector, offset, the 66 words, the length

# The T1 verifier's measured costs (docs/06, at 26 queries, 2 folds, 64
# coefficients, 1,253 Merkle Keccak calls, 58,410 proof bytes).
FIXED = 29_401 + 324_799 + 36_006 + 50_193   # transcript, composition, claims, calls
PER_HASH = 409_230 / 1_253                    # a multiproof's work a Keccak call
PER_QUERY_DEEP = (314_315 - 36_006) / 26      # one query's DEEP value
PER_FOLD = 5_000                              # one query's fold
PER_COEF_QUERY = 70                           # one query's last-layer coefficient
PER_COEF = 78                                 # one coefficient's load and check
PER_BYTE = (86_593 - 50_193) / 58_410         # the frame's copy of the proof


def run(cmd, env=None):
    p = subprocess.Popen(cmd, stdout=subprocess.PIPE, text=True, env=env)
    out = p.stdout.read()
    _, status, ru = os.wait4(p.pid, 0)
    assert status == 0, cmd
    return dict(kv.split("=") for kv in out.split()), ru.ru_maxrss / 1024


def hashes(log_l, q, folds, trials=200):
    """Expected multiproof Keccak calls: each tree's distinct leaves and the
    distinct nodes above them, over random query positions."""
    import random
    rng, total = random.Random(1), 0
    for _ in range(trials):
        pos = [rng.randrange(1 << log_l) for _ in range(q)]
        for d in [log_l, log_l] + [log_l - 3 * (l + 1) for l in range(folds)]:
            s = {p & ((1 << d) - 1) for p in pos}
            total += len(s)
            for _ in range(d):
                s = {x >> 1 for x in s}
                total += len(s)
    return total / trials


def point(rel, b, g, f, h):
    plan, _ = run([os.path.join(rel, "t1_plan"), str(b), str(g), "20", "20", str(f), "transfer"])
    q = int(plan["queries"])
    env = dict(os.environ, NONOS_PROVER_THREADS="4")
    row, mb = run([os.path.join(rel, "t1_row"), str(b), str(q), "0", "0", "0", str(f), h, "compact", "transfer"], env)
    n_bytes, zeros = int(row["bytes"]), int(row["zeros"])
    folds, last = (LOG_T - f) // 3, 1 << f
    log_l = LOG_T + b
    e = (FIXED + PER_HASH * hashes(log_l, q, folds) + PER_QUERY_DEEP * q
         + q * (PER_FOLD * folds + PER_COEF_QUERY * last) + PER_COEF * 3 * last + PER_BYTE * n_bytes)
    pad = -n_bytes % 32
    z = HEAD_ZEROS + zeros + pad
    n = HEAD_BYTES + n_bytes + pad - z
    floor = 21000 + 10 * z + 40 * n
    total = 21000 + max(4 * z + 16 * n + e, 10 * z + 40 * n)
    grind = (2 ** g + (folds + 1) * 2 ** 20) / RATE
    return dict(rate=b, grind=g, final=f, digest=h, queries=q, bits=float(plan["summed"]), bytes=n_bytes,
                floor=floor, e=round(e), total=round(total), prove_s=round(float(row["prove_s"]) + grind, 1),
                peak_mb=round(mb))


def main():
    rel = sys.argv[1]
    rows = []
    for h in ("k25", "k32"):
        for b in (3, 4, 5, 6):
            for g in (20, 24, 26, 28, 32):
                for f in (3, 6):
                    r = point(rel, b, g, f, h)
                    rows.append(r)
                    print(r, flush=True)
    if "--json" in sys.argv:
        json.dump(rows, open(sys.argv[sys.argv.index("--json") + 1], "w"), indent=1)


if __name__ == "__main__":
    main()
