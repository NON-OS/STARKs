# NONOS Operating System (AGPL-3.0-or-later)
"""The repository's documentation standard, checked.

    python3 ci/docs_standard.py --root .

Fails, listing each offence, if a tracked Rust file has no `//!` module
header, a crate (a directory with a Cargo.toml) or a verifier directory has
no README.md, a Vyper contract has no NatSpec `@title` and `@notice`, or a
tracked document or source file holds an em dash, or the word "wrap"
outside Rust's own `unwrap` and `wrapping_*`, the README's statement that
nothing is wrapped, and the verifiers' page, which records that no proof is
(docs/05): the proofs are transparent STARKs end to end. Files over 200 lines are
reported, not failed: format 7's crates, which are being retired, still
hold many, and generated contracts are as long as their generators make
them."""

import argparse
import os
import re
import subprocess
import sys

DIRS = ["evm", "evm/vyper", "evm/src", "evm/tests", "ci", "spec", "lean", "ref"]
EM = chr(0x2014)  # the em dash
WRAP = re.compile(r"wrap", re.I)
STD = re.compile(r"unwrap|wrapping_(add|mul|sub)", re.I)
WRAP_OK = {"docs/05-verifiers.md"}
TEXT = (".rs", ".py", ".vy", ".sol", ".lean", ".md", ".zig", ".mjs", ".toml", ".yml")


def tracked(root):
    out = subprocess.run(["git", "-C", root, "ls-files"], capture_output=True, text=True, check=True)
    return [f for f in out.stdout.split("\n") if f]


def offences(root):
    files = tracked(root)
    bad = []
    for f in files:
        path = os.path.join(root, f)
        if not os.path.isfile(path):
            continue
        if f.endswith(".rs"):
            if not any(ln.startswith("//!") for ln in open(path, errors="replace")):
                bad.append(f"{f}: no //! module header")
        if f.endswith(".vy"):
            text = open(path, errors="replace").read()
            for tag in ("@title", "@notice"):
                if tag not in text:
                    bad.append(f"{f}: no NatSpec {tag}")
        if f.endswith(TEXT):
            text = open(path, errors="replace").read()
            if EM in text:
                bad.append(f"{f}: an em dash")
            if f not in WRAP_OK and f != "ci/docs_standard.py":
                for n, ln in enumerate(text.split("\n"), 1):
                    rest = STD.sub("", ln)
                    if WRAP.search(rest) and not (f == "README.md" and "No wrap" in ln):
                        bad.append(f"{f}:{n}: the word wrap")
    crates = sorted({os.path.dirname(f) for f in files if f.endswith("Cargo.toml") and os.path.dirname(f)})
    for d in crates + DIRS:
        if not os.path.isfile(os.path.join(root, d, "README.md")):
            bad.append(f"{d}/: no README.md")
    return bad


def long_files(root):
    out = []
    for f in tracked(root):
        if f.endswith((".rs", ".py", ".lean")) and not f.startswith(("nonos-stark/", "stark_proofs/")):
            n = sum(1 for _ in open(os.path.join(root, f), errors="replace"))
            if n > 200:
                out.append((n, f))
    return sorted(out, reverse=True)


def main():
    a = argparse.ArgumentParser()
    a.add_argument("--root", default=".")
    root = a.parse_args().root
    for n, f in long_files(root):
        print(f"note: {f} is {n} lines")
    bad = offences(root)
    for b in bad:
        print(b)
    print(f"{len(bad)} offences against the documentation standard")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
