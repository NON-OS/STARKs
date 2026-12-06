# NONOS Operating System (AGPL-3.0-or-later)
"""The lever table: each row proved, encoded, decoded and verified by
t1_row, with the prover's peak memory, and the transaction total by
EIP-7623 for one transfer: 21000 + max(4z + 16n + E, 10z + 40n), z and n the
zero and nonzero bytes of the proof and the 1,826-byte record (counted
nonzero).

    python3 t1lab/table.py <release dir> [E] [attest|transfer]

E is the verifier's execution gas; without it the floor term is reported,
which binds whenever E < 24n + 6z."""

import os
import subprocess
import sys

RECORD = 1826
GRINDS = (24, 20, 20)
ROWS = [(b, h, w) for b in (6, 8, 10) for h, w in (("k32", "v1"), ("k25", "compact"))]


def run(cmd):
    p = subprocess.Popen(cmd, stdout=subprocess.PIPE, text=True)
    out = p.stdout.read()
    _, status, ru = os.wait4(p.pid, 0)
    assert status == 0, cmd
    return dict(kv.split("=") for kv in out.split()), ru.ru_maxrss / 1024


def main():
    rel = sys.argv[1]
    e = int(sys.argv[2]) if len(sys.argv) > 2 and sys.argv[2] != "-" else None
    circuit = sys.argv[3] if len(sys.argv) > 3 else "attest"
    print("| rate | q | digest | wire | proof B | zero B | floor gas | total | prover s | MB | summed (Johnson, BCIKS20) | capacity heuristic |")
    print("|---|---:|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|")
    for b, h, w in ROWS:
        plan, _ = run([f"{rel}/t1_plan", str(b), *map(str, GRINDS), "3", circuit])
        q = plan["queries"]
        r, mb = run([f"{rel}/t1_row", str(b), q, *map(str, GRINDS), "3", h, w, circuit])
        z, n = int(r["zeros"]), int(r["bytes"]) - int(r["zeros"]) + RECORD
        floor = 21000 + 10 * z + 40 * n
        total = "" if e is None else f"{21000 + max(4 * z + 16 * n + e, 10 * z + 40 * n):,}"
        dig = "25" if h == "k25" else "32"
        print(f"| 2^-{b} | {q} | {dig} | {w} | {int(r['bytes']):,} | {z:,} | {floor:,} | {total} | "
              f"{float(r['prove_s']):.1f} | {mb:.0f} | {float(r['summed']):.2f} | {r['capacity_heuristic']} |")


if __name__ == "__main__":
    main()
