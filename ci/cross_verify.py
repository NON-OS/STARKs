# NONOS Operating System (AGPL-3.0-or-later)
"""Every verifier of the T1 transfer on the same cases: the pinned proof
(spec/t1) and forgeries made from it. The Rust verifier, the wasm module, the
Vyper verifier and the Yul verifier must each accept the pinned proof, refuse
every forgery, and so agree on every case.

    python3 ci/cross_verify.py RUST_BIN WASM [--node node]

RUST_BIN is target/release/t1_verify_dir; WASM the nox_verify_wasm module.
The Vyper and Yul verifiers run on titanoboa (pip install -r
evm/requirements.lock). Exit 0 when all agree as required, 1 otherwise."""
import argparse
import json
import os
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SPEC = os.path.join(ROOT, "spec", "t1")
P = 2**64 - 2**32 + 1


def cases():
    """(name, proof, words): the pinned proof first, then its forgeries."""
    proof = open(os.path.join(SPEC, "proof.bin"), "rb").read()
    words = json.load(open(os.path.join(SPEC, "words.json")))["words"]
    out = [("000_pinned", proof, words)]
    for k in range(64):
        at = k * (len(proof) - 1) // 63
        bad = bytearray(proof)
        bad[at] ^= 1 << (k % 8)
        out.append((f"1{k:02d}_flip_byte_{at}", bytes(bad), words))
    for i in (0, 11, 44, 48, 65, len(words) - 1):
        w = list(words)
        w[i] = (w[i] + 1) % P
        out.append((f"2{i:02d}_word_{i}", proof, w))
    out.append(("300_truncated", proof[:-1], words))
    out.append(("301_extended", proof + b"\0", words))
    return out


def write(d, all_cases):
    for name, proof, words in all_cases:
        open(os.path.join(d, name + ".bin"), "wb").write(proof)
        open(os.path.join(d, name + ".words"), "w").write("".join(f"{w}\n" for w in words))


def verdicts(cmd):
    out = subprocess.run(cmd, check=True, capture_output=True, text=True).stdout
    return dict(line.split() for line in out.splitlines() if line.strip())


def evm(all_cases):
    """The Vyper and the Yul verifier: true is accept; false or a revert, refuse."""
    sys.path.insert(0, os.path.join(ROOT, "evm", "tests"))
    import boa
    from evm import deploy_args, yul_parts
    from test_t1_verifier import PARTS
    vy = os.path.join(ROOT, "evm", "vyper")
    parts = [boa.load(os.path.join(vy, f"{n}.vy")).address for n in PARTS]
    vyper = boa.load(os.path.join(vy, "t1_verifier.vy"), parts)
    yul = deploy_args("src/T1VerifierYul.sol", "T1VerifierYul", [[p.address for p in yul_parts()]])
    res = {"vyper": {}, "yul": {}}
    for name, proof, words in all_cases:
        for label, c in (("vyper", vyper), ("yul", yul)):
            try:
                ok = bool(c.verify(proof, words))
            except Exception:
                ok = False
            res[label][name] = "accept" if ok else "refuse"
    return res


def main():
    global SPEC
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("rust")
    ap.add_argument("wasm")
    ap.add_argument("--node", default="node")
    ap.add_argument("--spec", default=SPEC, help="a statement directory: proof.bin and words.json")
    a = ap.parse_args()
    SPEC = a.spec
    all_cases = cases()
    with tempfile.TemporaryDirectory() as d:
        write(d, all_cases)
        got = {"rust": verdicts([a.rust, d]),
               "wasm": verdicts([a.node, os.path.join(ROOT, "nox_verify_wasm", "js", "verify_dir.mjs"), a.wasm, d])}
    got.update(evm(all_cases))
    # First: every verifier accepts the pinned proof, or the forgeries below
    # were refused against nothing and the run stops.
    honest = all(v.get("000_pinned") == "accept" for v in got.values())
    print(f"honest: {'accepted' if honest else 'refused'}")
    if not honest:
        print(", ".join(f"{k} {v.get('000_pinned', 'missing')}" for k, v in got.items()))
        return 1
    bad = 0
    for name, _, _ in all_cases:
        want = "accept" if name == "000_pinned" else "refuse"
        row = {k: v.get(name, "missing") for k, v in got.items()}
        if any(v != want for v in row.values()):
            bad += 1
            print(f"FAIL {name}: want {want}, " + ", ".join(f"{k} {v}" for k, v in row.items()))
    verdict = f"all agree: the proof of {os.path.relpath(SPEC, ROOT)} accepted, every forgery refused" if not bad else f"FAILED: {bad} cases off"
    print(f"{len(all_cases)} cases, {len(got)} verifiers (rust, wasm, vyper, yul): {verdict}")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
