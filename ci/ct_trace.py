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
- ct_probe::stages::trace_stage and ct_probe::stages::comp_stage, run by
  prove_paths (with --gen and --gen-with ops_paths): the prover (stark8 prove_with) on NPW1 transfers
  that pass the checks, to the trace tree, then from the quotient to the
  composition tree (alpha fixed, as it is public).

    python3 ci/ct_trace.py BIN [--seeds N] [--collect FUNCTION] [--gen]

BIN is ct_probe/target/release/trace_paths or ops_paths. Needs valgrind.
Exit 0 when every profile equals the first."""
import argparse
import os
import re
import subprocess
import sys
import tempfile

GLIBC = re.compile(r"^(_int_|malloc|free|realloc|calloc|unlink_chunk|alloc_perturb|__mem(cpy|move|set)_|0x0)")
LIBC = re.compile(r"/libc\.so")
POS = re.compile(r"^(0x[0-9a-f]+|[+-]\d+|\*)$")


def by_address(path):
    """Counts by address outside glibc: instructions, calls made (how many)
    and conditional jumps (executed, taken, target). A jump line gives its
    source on the position line after it."""
    names, cur, last, call, calls, jump = {}, None, [0, 0], None, 0, None
    objs, ob, in_libc = {}, None, False
    counts = {}

    def pos(tok, i):
        if tok == "*":
            return last[i]
        return last[i] + int(tok) if tok[0] in "+-" else int(tok, 16) if tok.startswith("0x") else int(tok)
    for line in open(path):
        line = line.rstrip("\n")
        # An object is named where it first shows, as the object of a
        # function (ob=) or of a callee (cob=); later records give its number.
        m = re.match(r"(c?ob)=\((\d+)\)(?: (.*))?", line)
        if m:
            if m.group(3):
                objs[m.group(2)] = m.group(3)
            if m.group(1) == "ob":
                ob = objs.get(m.group(2), "")
            continue
        m = re.match(r"(c?fn)=\((\d+)\)(?: (.*))?", line)
        if m:
            if m.group(1) == "fn":
                in_libc = LIBC.search(ob or "") is not None
            if m.group(3):
                names[m.group(2)] = m.group(3)
            name = names.get(m.group(2), m.group(2))
            cur, call = (name, None) if m.group(1) == "fn" else (cur, name)
            continue
        m = re.match(r"^calls=(\d+) ", line)
        if m:
            calls = int(m.group(1))
            continue
        m = re.match(r"^jcnd=(\d+)/(\d+) (\S+)", line)
        if m:
            jump = m.groups()
            continue
        t = line.split()
        if len(t) >= 2 and POS.match(t[0]):
            last = [pos(t[0], 0), pos(t[1], 1)]
            if in_libc or GLIBC.match(cur or ""):
                call = jump = None
                continue
            if jump is not None:
                key = (cur, "jcnd", last[0]) + jump
                counts[key] = counts.get(key, 0) + 1
                jump = None
            elif call is not None:
                key = (cur, "call", last[0], call)
                counts[key] = counts.get(key, 0) + calls
                call = None
            elif len(t) >= 3:
                key = (cur, "ir", last[0])
                counts[key] = counts.get(key, 0) + int(t[2])
    return counts


# glibc named first as the object of a callee, then entered by its number:
# only the call from main may count.
NAMED_LATER = """positions: instr line
events: Ir
ob=(1) /bin/x
fn=(1) main
cob=(2) /usr/lib/x86_64-linux-gnu/libc.so.6
cfn=(2) __libc_malloc2
calls=1 0x10 0
0x20 0 5
ob=(2)
fn=(2)
0x10 0 7
jcnd=1/2 0x14 0
0x12 0
"""


def self_test(d):
    """True when glibc is set aside wherever callgrind first names it."""
    path = os.path.join(d, "named_later")
    with open(path, "w") as f:
        f.write(NAMED_LATER)
    return by_address(path) == {("main", "call", 0x20, "__libc_malloc2"): 1}


HEADER = re.compile(r"^(pid|cmd|creator|desc|version|part|positions|events):")


def profile(binary, seed, d, collect, gen, gen_with, heap=False):
    out = os.path.join(d, f"cg.{seed}")
    arg = str(seed)
    if gen:
        # The input is written by one process and read by another, so the
        # heap is laid out the same before the collected function runs.
        arg = os.path.join(d, f"in.{seed}")
        subprocess.run([gen_with or binary, "gen", str(seed), arg], capture_output=True, check=True)
    run = subprocess.run(["valgrind", "--tool=callgrind", f"--callgrind-out-file={out}",
                          "--collect-jumps=yes", "--dump-instr=yes",
                          f"--toggle-collect={collect}*", binary, arg],
                         capture_output=True, text=True, check=True)
    total = re.search(r"Collected : (\d+)", run.stderr)
    if heap:
        return int(total.group(1)) if total else 0, by_address(out)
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
    ap.add_argument("--gen-with", help="with --gen: the bin that writes the inputs, in place of BIN")
    ap.add_argument("--set-aside-heap", action="store_true",
                    help="compare by address outside glibc (libc.so, by object): its branches "
                         "follow the heap the public setup leaves (calls into it still count)")
    a = ap.parse_args()
    with tempfile.TemporaryDirectory() as d:
        if a.set_aside_heap and not self_test(d):
            print("glibc named on a callee line is not set aside")
            return 2
        runs = [profile(a.binary, s, d, a.collect, a.gen, a.gen_with, a.set_aside_heap)
                for s in range(1, a.seeds + 1)]
    first_total, first = runs[0]
    if first_total == 0:
        print(f"nothing collected: {a.collect} was not found")
        return 1
    bad = [s for s, (_, lines) in enumerate(runs, 1) if lines != first]
    totals = ", ".join(str(t) for t, _ in runs)
    jumps = sum(1 for k in first if k[1] == "jcnd") if a.set_aside_heap else sum(l.startswith("jcnd=") for l in first)
    if bad:
        print(f"{a.collect} differs on seeds {bad}: instructions {totals}")
        if a.set_aside_heap:
            other = runs[bad[0] - 1][1]
            where = sorted({k[0] for k in set(first) ^ set(other)}
                           | {k[0] for k in first if k in other and first[k] != other[k]})
            print(f"  differing records lie in: {where[:8]}")
        return 1
    if a.set_aside_heap:
        first_total = sum(v for k, v in first.items() if k[1] == "ir")
    print(f"{a.collect}, {a.seeds} seeds of one public shape: the same {first_total:,} "
          f"instructions and the same counts in all {jumps} conditional jump records"
          + (", glibc set aside" if a.set_aside_heap else ""))
    return 0


if __name__ == "__main__":
    sys.exit(main())
