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

The limit of the method: wasmtime charges fuel per operator executed, so
two paths of the same length cost the same fuel; a branch on a secret
between arms of equal length is not seen here (the native callgrind
check sees each jump taken). What it does see is any difference in the
number of operators executed, in the wasm the browser runs.

    python3 ci/ct_wasm.py WASM OPS_PATHS [--seeds N]

WASM is ct_probe/target/wasm32-unknown-unknown/release/ct_probe.wasm,
OPS_PATHS ct_probe/target/release/ops_paths. Needs the wasmtime package
(pip install wasmtime==51.0.0). Exit 0 when every export burns the same fuel for
every seed."""
import argparse
import os
import subprocess
import sys
import tempfile

import wasmtime

EXPORTS = ("ct_ops", "ct_fill", "ct_stages")
TANK = 10**13
# 64 KiB pages reserved for the bump allocator before any measure.
PAGES = 60_000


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


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("wasm")
    ap.add_argument("ops_paths")
    ap.add_argument("--seeds", type=int, default=4)
    a = ap.parse_args()
    config = wasmtime.Config()
    config.consume_fuel = True
    engine = wasmtime.Engine(config)
    module = wasmtime.Module.from_file(engine, a.wasm)
    fuel = {e: [] for e in EXPORTS}
    with tempfile.TemporaryDirectory() as d:
        path = os.path.join(d, "input")
        for seed in range(1, a.seeds + 1):
            subprocess.run([a.ops_paths, "gen", str(seed), path], check=True, capture_output=True)
            npw = open(path, "rb").read()
            for e in EXPORTS:
                fuel[e].append(burn(module, engine, npw, e))
    bad = 0
    for e, f in fuel.items():
        same = len(set(f)) == 1
        bad += not same
        print(f"{e}: {f[0]:,} fuel" + ("" if same else f" DIFFERS: {f}") + f" over {a.seeds} seeds")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
