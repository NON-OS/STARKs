# NONOS Operating System (AGPL-3.0-or-later)
"""The decode_t1 fuzz corpus as verifier cases, for the wasm module against
the native verifier (nox_verify_wasm/README.md). Each corpus input becomes two
proofs with the 80 words of spec/t1: the input itself, and the pinned proof
with the input written over it at the offset its first four bytes name
(little endian, modulo the proof length). The pinned proof is the one
case that must be accepted.

    python3 ci/corpus_cases.py DIR
    target/release/t1_verify_dir DIR | sort > native.txt
    node nox_verify_wasm/js/verify_dir.mjs NOX_VERIFY_WASM DIR | sort > wasm.txt
    diff native.txt wasm.txt

DIR is created empty; each case is NAME.bin and NAME.words."""
import json
import os
import struct
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
CORPUS = os.path.join(ROOT, "fuzz", "corpus", "decode_t1")


def splice(base, data):
    if len(data) < 4 or len(data) >= len(base):
        return data
    at = struct.unpack("<I", data[:4])[0] % len(base)
    out = bytearray(base)
    for i, x in enumerate(data[4:]):
        if at + i >= len(out):
            break
        out[at + i] = x
    return bytes(out)


def main(d):
    os.makedirs(d)
    base = open(os.path.join(ROOT, "spec", "t1", "proof.bin"), "rb").read()
    words = json.load(open(os.path.join(ROOT, "spec", "t1", "words.json")))["words"]
    text = "".join(f"{w}\n" for w in words)
    cases = {"pinned": base}
    for name in sorted(os.listdir(CORPUS)):
        data = open(os.path.join(CORPUS, name), "rb").read()
        cases[f"s_{name}"], cases[f"r_{name}"] = splice(base, data), data
    for name, proof in cases.items():
        open(os.path.join(d, f"{name}.bin"), "wb").write(proof)
        open(os.path.join(d, f"{name}.words"), "w").write(text)
    print(f"{len(cases)} cases in {d}")


if __name__ == "__main__":
    main(sys.argv[1])
