# NONOS Operating System (AGPL-3.0-or-later)
"""The trace fill on secrets, run and compared: ct_probe/trace_paths fills
the trace (air8::shield::trace::trace) of witnesses with one public shape
and secrets drawn from different seeds, each under callgrind, collecting
in the fill alone with every instruction and every conditional jump
counted (executed and taken). The fill takes no branch, and no different
number of steps, on a secret when the profiles are the same for every
seed. A branch on a position bit, a dummy flag or a value shows as a jump
taken a different number of times.

    python3 ci/ct_trace.py BIN [--seeds N]

BIN is ct_probe/target/release/trace_paths. Needs valgrind. Exit 0 when
every profile equals the first."""
import argparse
import os
import re
import subprocess
import sys
import tempfile

HEADER = re.compile(r"^(pid|cmd|creator|desc|version|part|positions|events):")


def profile(binary, seed, d):
    out = os.path.join(d, f"cg.{seed}")
    run = subprocess.run(["valgrind", "--tool=callgrind", f"--callgrind-out-file={out}",
                          "--collect-jumps=yes", "--dump-instr=yes",
                          "--toggle-collect=trace_paths::fill*", binary, str(seed)],
                         capture_output=True, text=True, check=True)
    total = re.search(r"Collected : (\d+)", run.stderr)
    lines = [l for l in open(out) if not HEADER.match(l)]
    return int(total.group(1)) if total else 0, lines


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("binary")
    ap.add_argument("--seeds", type=int, default=4)
    a = ap.parse_args()
    with tempfile.TemporaryDirectory() as d:
        runs = [profile(a.binary, s, d) for s in range(1, a.seeds + 1)]
    first_total, first = runs[0]
    if first_total == 0:
        print("nothing collected: the fill was not found")
        return 1
    bad = [s for s, (_, lines) in enumerate(runs, 1) if lines != first]
    totals = ", ".join(str(t) for t, _ in runs)
    jumps = sum(l.startswith("jcnd=") for l in first)
    if bad:
        print(f"the fill differs on seeds {bad}: instructions {totals}")
        return 1
    print(f"{a.seeds} witnesses, one public shape: the same {first_total:,} instructions and the "
          f"same counts in all {jumps} conditional jump records of the fill")
    return 0


if __name__ == "__main__":
    sys.exit(main())
