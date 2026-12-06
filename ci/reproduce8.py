# NONOS Operating System (AGPL-3.0-or-later)
"""Format 8's prover and verifier binaries, built clean twice from two source
trees with the build paths remapped, must be identical and each build must
finish within the limit.

    python3 ci/reproduce8.py [--limit SECONDS]

Exits 1 on a differing binary or a slow build; prints each binary's sha256
and each build's seconds."""

import argparse
import hashlib
import os
import subprocess
import sys
import tempfile
import time

BINS = ["verify8_cases", "emit_attest8", "emit_kat8", "bench_attest8"]


def build(src):
    home = os.path.expanduser("~")
    env = dict(os.environ, CARGO_TARGET_DIR=os.path.join(src, "target"), RUSTFLAGS=" ".join([
        f"--remap-path-prefix={src}=/src",
        f"--remap-path-prefix={home}/.cargo=/cargo",
        f"--remap-path-prefix={home}/.rustup=/rustup"]))
    t = time.time()
    subprocess.run(["cargo", "build", "--release", "--locked", "-p", "air8", "-p", "nox_verify",
                    "--bins"], cwd=src, env=env, check=True)
    secs = time.time() - t
    out = {b: hashlib.sha256(open(os.path.join(src, "target", "release", b), "rb").read())
           .hexdigest() for b in BINS}
    return secs, out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--limit", type=float, default=120)
    a = ap.parse_args()
    root = subprocess.run(["git", "rev-parse", "--show-toplevel"], capture_output=True,
                          text=True, check=True).stdout.strip()
    runs = []
    with tempfile.TemporaryDirectory() as tmp:
        for name in ("one", "two"):
            src = os.path.join(tmp, name)
            os.makedirs(src)
            archive = subprocess.run(["git", "archive", "HEAD"], cwd=root, capture_output=True,
                                     check=True).stdout
            subprocess.run(["tar", "-x", "-C", src], input=archive, check=True)
            runs.append(build(src))
    bad = 0
    for b in BINS:
        same = runs[0][1][b] == runs[1][1][b]
        print(f"{b:<14} {runs[0][1][b]} {'identical' if same else 'DIFFERS ' + runs[1][1][b]}")
        bad += not same
    for (secs, _), name in zip(runs, ("one", "two")):
        print(f"clean build {name}: {secs:.0f} s (limit {a.limit:.0f} s)")
        bad += secs > a.limit
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
