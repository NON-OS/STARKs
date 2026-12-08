# NONOS Operating System (AGPL-3.0-or-later)
"""The secret paths of the prover in the compiled code: ct_probe built for
x86-64 and wasm32, each function of it read for a conditional branch.

- The field operations, the swap by a position bit (`tree::cswap`, which
  `tree::pick` uses) and the select by the dummy flag (`tree::pick_u64`)
  have none: no `jcc` on x86-64; no `if`, `br_if` or `br_table` in wasm.
- The walk up a spent path (`ct_walk`) has loop control only: on x86-64
  each `jcc` follows a `cmp` of a register with a constant (a counter);
  in wasm there is no `if` or `br_table` and each `br_if` closes a loop.

    python3 ci/ct_check.py SO WASM

SO is ct_probe/target/release/libct_probe.so, WASM
ct_probe/target/wasm32-unknown-unknown/release/ct_probe.wasm. Reads them
with objdump and with wasm-tools print (or wasm2wat). Exit 0 when all hold."""
import re
import shutil
import subprocess
import sys

NONE = ["ct_fp_mul", "ct_fp_add", "ct_fp_sub", "4tree5cswap", "ct_pick_u64"]
LOOPS = ["ct_walk"]


def bodies(lines, start):
    """name -> lines of each function, by the header pattern `start`."""
    out, cur = {}, None
    for line in lines:
        m = re.match(start, line)
        if m:
            cur = m.group(1)
            out[cur] = []
        elif cur is not None:
            out[cur].append(line.strip())
    return out


def find(funcs, key):
    hits = [n for n in funcs if n == key or (key.startswith("4") and key in n)]
    if len(hits) != 1:
        sys.exit(f"{key}: {len(hits)} functions match")
    return funcs[hits[0]]


def x86(path):
    text = subprocess.run(["objdump", "-d", "--no-show-raw-insn", "-M", "intel", path],
                          check=True, capture_output=True, text=True).stdout.splitlines()
    funcs = bodies(text, r"[0-9a-f]+ <(.+)>:")
    ops = {n: [l.split("\t", 1)[1].strip() for l in b if "\t" in l] for n, b in funcs.items()}
    bad = []
    for key in NONE + LOOPS:
        code = find(ops, key)
        for i, ins in enumerate(code):
            if not re.match(r"j(?!mp)[a-z]+\s", ins):
                continue
            prev = code[i - 1] if i else ""
            if key in NONE or not re.match(r"cmp\s+[a-z0-9]+,0x[0-9a-f]+$", prev):
                bad.append(f"x86-64 {key}: {prev} / {ins}")
    return bad


def wasm(path):
    tool = ["wasm-tools", "print"] if shutil.which("wasm-tools") else ["wasm2wat"]
    text = subprocess.run(tool + [path], check=True, capture_output=True, text=True).stdout.splitlines()
    funcs = bodies(text, r"\s*\(func \$(\S+)")
    bad = []
    for key in NONE + LOOPS:
        loops = set()
        for ins in find(funcs, key):
            op = ins.split()[0] if ins else ""
            m = re.match(r"loop\b.*label = @(\d+)", ins)
            if m:
                loops.add(m.group(1))
            if op in ("if", "br_table") or (op == "br_if" and key in NONE):
                bad.append(f"wasm {key}: {ins}")
            elif op == "br_if":
                target = re.search(r"@(\d+)", ins)
                if not target or target.group(1) not in loops:
                    bad.append(f"wasm {key}: {ins} leaves no loop")
    return bad


def main():
    if len(sys.argv) != 3:
        sys.exit(__doc__)
    bad = x86(sys.argv[1]) + wasm(sys.argv[2])
    for b in bad:
        print("BRANCH", b)
    names = ", ".join(NONE + LOOPS)
    print(f"{names}: " + ("no branch on a value, x86-64 and wasm32" if not bad else f"{len(bad)} branches"))
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
