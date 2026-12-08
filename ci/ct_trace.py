# NONOS Operating System (AGPL-3.0-or-later)
"""Secret paths of the prover, run and compared: a ct_probe bin runs one
function on inputs of one public shape and secrets drawn from different
seeds, each under callgrind, collecting in that function alone with every
instruction and every conditional jump counted (executed and taken). The
function takes no branch, and no different number of steps, on a secret
when the profiles are the same for every seed. A branch on a position bit,
a dummy flag or a value shows as a jump taken a different number of times.

- trace_paths::fill: the whole transfer trace fill (air8::shield::trace).
- ops_paths::measure (with --gen): ops 1, 2 and 3 of the device API
  (shield_kit) over NPW1 transfers that pass the checks.
- prove_paths::measure: the prover (stark8 prove_with) to its first
  transcript draw: the zero-knowledge rows, the interpolation, the
  extension over L and the salted trace tree, on secrets and entropy.

    python3 ci/ct_trace.py BIN [--seeds N] [--collect FUNCTION] [--gen]

BIN is ct_probe/target/release/trace_paths or ops_paths. Needs valgrind.
Exit 0 when every profile equals the first."""
import argparse
import os
import re
import subprocess
import sys
import tempfile

HEADER = re.compile(r"^(pid|cmd|creator|desc|version|part|positions|events):")


def profile(binary, seed, d, collect, gen):
    out = os.path.join(d, f"cg.{seed}")
    arg = str(seed)
    if gen:
        # The input is written by one process and read by another, so the
        # heap is laid out the same before the collected function runs.
        arg = os.path.join(d, f"in.{seed}")
        subprocess.run([binary, "gen", str(seed), arg], capture_output=True, check=True)
    run = subprocess.run(["valgrind", "--tool=callgrind", f"--callgrind-out-file={out}",
                          "--collect-jumps=yes", "--dump-instr=yes",
                          f"--toggle-collect={collect}*", binary, arg],
                         capture_output=True, text=True, check=True)
    total = re.search(r"Collected : (\d+)", run.stderr)
    lines = [l for l in open(out) if not HEADER.match(l)]
    return int(total.group(1)) if total else 0, lines


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("binary")
    ap.add_argument("--seeds", type=int, default=4)
    ap.add_argument("--collect", default="trace_paths::fill",
                    help="the function to collect in (trace_paths::fill, ops_paths::measure)")
    ap.add_argument("--gen", action="store_true",
                    help="write each input with `BIN gen SEED FILE` first, then run `BIN FILE`")
    a = ap.parse_args()
    with tempfile.TemporaryDirectory() as d:
        runs = [profile(a.binary, s, d, a.collect, a.gen) for s in range(1, a.seeds + 1)]
    first_total, first = runs[0]
    if first_total == 0:
        print(f"nothing collected: {a.collect} was not found")
        return 1
    bad = [s for s, (_, lines) in enumerate(runs, 1) if lines != first]
    totals = ", ".join(str(t) for t, _ in runs)
    jumps = sum(l.startswith("jcnd=") for l in first)
    if bad:
        print(f"{a.collect} differs on seeds {bad}: instructions {totals}")
        return 1
    print(f"{a.collect}, {a.seeds} seeds of one public shape: the same {first_total:,} "
          f"instructions and the same counts in all {jumps} conditional jump records")
    return 0


if __name__ == "__main__":
    sys.exit(main())
