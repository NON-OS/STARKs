# NONOS Operating System (AGPL-3.0-or-later)
"""Differential fuzz across the T1 verifiers: random user transfers (the
random_user emitter of t1lab: own key, asset, notes, tree, insert, dummy
inputs, bound words; or, with --npw, the transfers the pool wallet core
builds), each proved, then the proof and random single-byte
forgeries of it (an offset and a non-zero XOR drawn at random, never the
proof itself) and a random public word changed, through the Rust verifier,
the wasm module, the Vyper verifier, the Yul verifier and the chain entry
(vyper/t1_entry.vy in front of the Yul verifier). Each proof must be
accepted by all five and each forgery refused by all five.

    python3 ci/diff_fuzz.py RUST_BIN WASM RANDOM_USER --seed S --count K --forged M
    python3 ci/diff_fuzz.py RUST_BIN WASM - --npw DIR --prove-npw PROVE_NPW --forged M

RUST_BIN is target/release/t1_verify_dir, WASM the nox_verify_wasm module,
RANDOM_USER target/release/random_user. Exit 0 when all agree."""
import argparse
import json
import os
import random
import shutil
import subprocess
import sys
import tempfile

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cross_verify import P, ROOT, verdicts, write  # noqa: E402


def cases(d, forged, rng):
    """(name, proof, words) for each transfer under d: the proof, then forgeries."""
    out = []
    for i in sorted(os.listdir(d)):
        proof = open(os.path.join(d, i, "proof.bin"), "rb").read()
        words = json.load(open(os.path.join(d, i, "words.json")))["words"]
        out.append((f"{i}_valid", proof, words))
        for k in range(forged):
            at, x = rng.randrange(len(proof)), rng.randrange(1, 256)
            bad = bytearray(proof)
            bad[at] ^= x
            out.append((f"{i}_{k:03d}_byte_{at}_xor_{x}", bytes(bad), words))
        w = list(words)
        j = rng.randrange(len(w))
        w[j] = (w[j] + rng.randrange(1, P)) % P
        out.append((f"{i}_word_{j}", proof, w))
    return out


def evm(all_cases):
    """The Vyper and Yul verifiers and the entry: true is accept; false or a revert, refuse."""
    sys.path.insert(0, os.path.join(ROOT, "evm", "tests"))
    import boa
    from evm import deploy_args, yul_parts
    from test_t1_verifier import PARTS
    vy = os.path.join(ROOT, "evm", "vyper")
    vparts = [boa.load(os.path.join(vy, f"{n}.vy")).address for n in PARTS]
    vyper = boa.load(os.path.join(vy, "t1_verifier.vy"), vparts)
    parts = [p.address for p in yul_parts()]
    yul = deploy_args("src/T1VerifierYul.sol", "T1VerifierYul", [parts])
    entry = boa.load(os.path.join(vy, "t1_entry.vy"), yul.address, parts)
    res = {"vyper": {}, "yul": {}, "entry": {}}
    for name, proof, words in all_cases:
        for label, c in (("vyper", vyper), ("yul", yul), ("entry", entry)):
            try:
                ok = bool(c.verify(proof, words))
            except Exception:
                ok = False
            res[label][name] = "accept" if ok else "refuse"
    return res


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("rust")
    ap.add_argument("wasm")
    ap.add_argument("random_user")
    ap.add_argument("--node", default="node")
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--count", type=int, default=3)
    ap.add_argument("--forged", type=int, default=20)
    ap.add_argument("--npw", help="instead of random_user: a directory of NPW1 transfers, each "
                    "<name>/witness.npw and words.json (the pool wallet core example random_wallet)")
    ap.add_argument("--prove-npw", help="target/release/prove_npw, with --npw")
    a = ap.parse_args()
    rng = random.Random(a.seed)
    with tempfile.TemporaryDirectory() as d:
        t = os.path.join(d, "t")
        if a.npw:
            shutil.copytree(a.npw, t)
            subprocess.run([a.prove_npw, t], check=True)
        else:
            subprocess.run([a.random_user, str(a.seed), str(a.count), t], check=True)
        all_cases = cases(t, a.forged, rng)
        os.mkdir(os.path.join(d, "c"))
        write(os.path.join(d, "c"), all_cases)
        js = os.path.join(ROOT, "nox_verify_wasm", "js", "verify_dir.mjs")
        got = {"rust": verdicts([a.rust, os.path.join(d, "c")]),
               "wasm": verdicts([a.node, js, a.wasm, os.path.join(d, "c")])}
    got.update(evm(all_cases))
    bad = 0
    for name, _, _ in all_cases:
        want = "accept" if name.endswith("_valid") else "refuse"
        row = {k: v.get(name, "missing") for k, v in got.items()}
        if any(v != want for v in row.values()):
            bad += 1
            print(f"FAIL {name}: want {want}, " + ", ".join(f"{k} {v}" for k, v in row.items()))
    n, k = len(all_cases), sum(name.endswith("_valid") for name, _, _ in all_cases)
    source = "wallet transfers (--npw)" if a.npw else "random transfers"
    print(f"seed {a.seed}: {k} {source}, {n - k} forgeries, {n} cases through "
          f"{len(got)} verifiers ({', '.join(got)}): " + ("all agree" if not bad else f"FAILED, {bad} cases off"))
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
