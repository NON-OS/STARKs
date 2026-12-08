# NONOS Operating System (AGPL-3.0-or-later)
"""The secret paths in the wasm build, run and compared: ct_probe built for
wasm32 runs under wasmtime with fuel metering, a fresh instance for every
input (an NPW1 transfer that passes the checks, written by ops_paths gen
with secrets from a seed), and each export is charged the fuel it burns:
ct_ops (ops 1, 2 and 3 of the device API), ct_fill (the trace fill) and
ct_stages (the prover to the composition tree, alpha fixed, after
ct_prepare builds the AIR from the public words, unmeasured). The fuel is
the same for every seed when the code takes no different number of steps
on a secret.

Fuel alone does not see a branch on a secret between arms of equal
length: wasmtime charges per operator executed. With --branches the
module is first rewritten (from `wasm-tools print` or `wasm2wat`) so
every br_if keeps two 64-bit counters in memory past the heap, how often
it ran and how often it was taken, and every br_table one per target;
the counters are read after each export and must be the same for every
seed too. Before the measure, a module with a branch between two arms of
equal fuel is run both ways: it must burn the same fuel and leave
different counters, or the check refuses to run.

    python3 ci/ct_wasm.py WASM OPS_PATHS [--seeds N] [--branches]

WASM is ct_probe/target/wasm32-unknown-unknown/release/ct_probe.wasm,
OPS_PATHS ct_probe/target/release/ops_paths. Needs the wasmtime package
(pip install wasmtime==51.0.0). Exit 0 when every export burns the same fuel for
every seed."""
import argparse
import os
import re
import shutil
import subprocess
import sys
import tempfile

import wasmtime

EXPORTS = ("ct_ops", "ct_fill", "ct_stages")
TANK = 10**13
# 64 KiB pages reserved for the bump allocator before any measure.
PAGES = 60_000


def instrument(wat):
    """The module with a pair of 64-bit counters (executed, taken) at every
    br_if and one per target at every br_table, kept in memory at the
    exported global ct_base, with loads, adds and stores only."""
    out, sites, size, locals_at = [], [], 0, None
    for line in wat.split("\n"):
        stripped = line.strip()
        ind = line[: len(line) - len(line.lstrip())]
        if stripped.startswith("(func "):
            out.append(line)
            locals_at = len(out)
            continue
        if locals_at is not None and stripped.startswith("(local "):
            out.append(line)
            locals_at = len(out)
            continue
        if locals_at is not None:
            out.insert(locals_at, ind + "(local $ct_s i32) (local $ct_a i32)")
            locals_at = None
        op = stripped.split(" ")[0]
        if op == "br_if":
            k = size
            size += 16
            sites.append((k, "br_if", stripped))
            out += [ind + x for x in (
                "local.set $ct_s", "global.get $ct_base", "global.get $ct_base",
                f"i64.load offset={k}", "i64.const 1", "i64.add", f"i64.store offset={k}",
                "global.get $ct_base", "global.get $ct_base", f"i64.load offset={k + 8}",
                "local.get $ct_s", "i32.const 0", "i32.ne", "i64.extend_i32_u", "i64.add",
                f"i64.store offset={k + 8}", "local.get $ct_s")]
        elif op == "br_table":
            n = len(re.findall(r"(?<![;@])\b\d+\b(?![;])", re.sub(r"\(;.*?;\)", "", stripped))) - 1
            k = size
            size += 8 * (n + 1)
            sites.append((k, "br_table", stripped))
            out += [ind + x for x in (
                "local.set $ct_s", "global.get $ct_base", "local.get $ct_s", f"i32.const {n}",
                "local.get $ct_s", f"i32.const {n}", "i32.lt_u", "select", "i32.const 3", "i32.shl",
                "i32.add", "local.tee $ct_a", "local.get $ct_a", f"i64.load offset={k}", "i64.const 1",
                "i64.add", f"i64.store offset={k}", "local.get $ct_s")]
        elif stripped.startswith("(memory ") and "ct_base" not in wat:
            out.append(line)
            out.append(ind + "(global $ct_base (mut i32) i32.const 0)")
            out.append(ind + '(export "ct_base" (global $ct_base))')
            continue
        out.append(line)
    return "\n".join(out), sites, size


def wat_of(path):
    tool = ["wasm-tools", "print"] if shutil.which("wasm-tools") else ["wasm2wat"]
    return subprocess.run(tool + [path], capture_output=True, text=True, check=True).stdout


def counts(module, engine, npw, export, size):
    """The fuel `export` burns on `npw` and the branch counters it leaves."""
    store = wasmtime.Store(engine)
    store.set_fuel(TANK)
    inst = wasmtime.Instance(store, module, [])
    ex = inst.exports(store)
    mem = ex["memory"]
    base = mem.size(store) * 65536
    mem.grow(store, size // 65536 + 1)
    ex["ct_base"].set_value(store, wasmtime.Val.i32(base))
    ex["ct_reserve"](store, PAGES)
    ptr = ex["ct_input"](store, len(npw))
    mem.write(store, npw, ptr)
    if export == "ct_stages":
        ex["ct_prepare"](store)
    mem.write(store, bytes(size), base)
    before = store.get_fuel()
    ex[export](store)
    return before - store.get_fuel(), bytes(mem.read(store, base, base + size))


def burn(module, engine, npw, export):
    """The fuel `export` burns on `npw`, in a fresh instance."""
    store = wasmtime.Store(engine)
    store.set_fuel(TANK)
    inst = wasmtime.Instance(store, module, [])
    inst.exports(store)["ct_reserve"](store, PAGES)
    ptr = inst.exports(store)["ct_input"](store, len(npw))
    inst.exports(store)["memory"].write(store, npw, ptr)
    if export == "ct_stages":
        inst.exports(store)["ct_prepare"](store)
    before = store.get_fuel()
    inst.exports(store)[export](store)
    return before - store.get_fuel()


EQUAL_ARMS = """(module
  (func (export "f") (param i32)
    (local i32)
    block
      local.get 0
      br_if 0
      i32.const 7
      local.set 1
      return
    end
    i32.const 9
    local.set 1)
  (memory (;0;) 1)
  (export "memory" (memory 0)))"""


def self_test(engine):
    """True when the equal-arm module burns the same fuel both ways and
    the counters tell the two ways apart."""
    text, _, size = instrument(EQUAL_ARMS)
    seen = []
    for wat, inst in ((EQUAL_ARMS, False), (text, True)):
        for x in (0, 1):
            store = wasmtime.Store(engine)
            store.set_fuel(TANK)
            ex = wasmtime.Instance(store, wasmtime.Module(engine, wasmtime.wat2wasm(wat)),
                                   []).exports(store)
            if inst:
                ex["ct_base"].set_value(store, wasmtime.Val.i32(1024))
            before = store.get_fuel()
            ex["f"](store, x)
            mem = bytes(ex["memory"].read(store, 1024, 1024 + size)) if inst else b""
            seen.append((before - store.get_fuel(), mem))
    plain, counted = seen[:2], seen[2:]
    return (plain[0][0] == plain[1][0] and counted[0][0] == counted[1][0]
            and counted[0][1] != counted[1][1])


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("wasm")
    ap.add_argument("ops_paths")
    ap.add_argument("--seeds", type=int, default=4)
    ap.add_argument("--branches", action="store_true",
                    help="also count, at every branch site, how often it ran and was taken")
    a = ap.parse_args()
    config = wasmtime.Config()
    config.consume_fuel = True
    engine = wasmtime.Engine(config)
    module = wasmtime.Module.from_file(engine, a.wasm)
    if a.branches:
        if not self_test(engine):
            print("the branch counters do not tell two arms of equal fuel apart")
            return 2
        text, sites, size = instrument(wat_of(a.wasm))
        module = wasmtime.Module(engine, wasmtime.wat2wasm(text))
    fuel = {e: [] for e in EXPORTS}
    taken = {e: [] for e in EXPORTS}
    with tempfile.TemporaryDirectory() as d:
        path = os.path.join(d, "input")
        for seed in range(1, a.seeds + 1):
            subprocess.run([a.ops_paths, "gen", str(seed), path], check=True, capture_output=True)
            npw = open(path, "rb").read()
            for e in EXPORTS:
                if a.branches:
                    f, c = counts(module, engine, npw, e, size)
                    fuel[e].append(f)
                    taken[e].append(c)
                else:
                    fuel[e].append(burn(module, engine, npw, e))
    bad = 0
    for e, f in fuel.items():
        same = len(set(f)) == 1 and (not a.branches or len(set(taken[e])) == 1)
        bad += not same
        note = ""
        if a.branches:
            c = taken[e][0]
            ran = sum(1 for i in range(0, len(c), 8) if int.from_bytes(c[i:i + 8], "little"))
            note = f", {len(sites)} branch sites, {ran} counters set, the same counts"
            if len(set(taken[e])) != 1:
                diffs = [i // 8 for i in range(0, len(c), 8)
                         if len({t[i:i + 8] for t in taken[e]}) > 1]
                note = f", BRANCH COUNTS DIFFER at counter offsets {[d * 8 for d in diffs[:5]]}"
        print(f"{e}: {f[0]:,} fuel" + ("" if len(set(f)) == 1 else f" DIFFERS: {f}") + note
              + f" over {a.seeds} seeds")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
