# NONOS Operating System (AGPL-3.0-or-later)
"""Differential test: the reference verifier against the gate's Rust check
(`nox_verify::format8`) on the pinned attestation proofs and mutants of them.

    python3 ref/differential.py <verify8_cases binary> [cases]

Both must accept every pinned proof and agree on every case: acceptance, and
the class of refusal (words, encoding, proof). Exits 1 on any disagreement."""

import os
import random
import subprocess
import sys
import tempfile

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import json  # noqa: E402

from field import P  # noqa: E402
from transfer8 import check as check_transfer  # noqa: E402
from verify8 import check  # noqa: E402

SPEC = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "spec", "attest8")
SLOTS = ("kernel", "capsule", "bootloader")


def pinned():
    for s in SLOTS:
        proof = open(os.path.join(SPEC, s, "proof.bin"), "rb").read()
        words = json.load(open(os.path.join(SPEC, s, "publics.json")))["publics"]
        yield s, proof, words


def mutants(n, rng):
    base = list(pinned())
    for name, proof, words in base:
        yield name, proof, words
    yield "swap", base[0][1], base[1][2]
    yield "kind", base[0][1], base[0][2][:8] + [2]
    yield "wide", base[0][1], base[0][2][:8] + [P]
    yield "short", base[0][1][:-1], base[0][2]
    yield "long", base[0][1] + b"\x00", base[0][2]
    for i in range(n):
        _, proof, words = base[i % 3]
        b = bytearray(proof)
        # Half the flips land in the head (roots, claims, nonces, last layer),
        # half anywhere; every eighth case writes p over an aligned word.
        at = rng.randrange(5, 4000) if i % 2 else rng.randrange(5, len(b))
        if i % 8 == 7:
            at -= (at - 5) % 8
            b[at:at + 8] = P.to_bytes(8, "big")
        else:
            b[at] ^= 1 << rng.randrange(8)
        yield f"m{i:04d}", bytes(b), words
    for i in range(n // 4):
        _, proof, words = base[i % 3]
        w = list(words)
        w[rng.randrange(8)] ^= 1
        yield f"w{i:04d}", proof, w


def transfer_cases(n, rng):
    """The pinned transfer proof, flips in its head and anywhere, and changed
    words: a constrained one, a bound one, a fee at 2^61, and the asset's
    top limb at 2^48."""
    d = os.path.join(SPEC, "..", "transfer8")
    proof = open(os.path.join(d, "proof.bin"), "rb").read()
    words = json.load(open(os.path.join(d, "words.json")))["words"]
    yield "transfer", proof, words
    for i, at in enumerate((24, 6, 44)):
        w = list(words)
        w[at] = (w[at] + 1) % P
        yield f"tw{i}", proof, w
    w = list(words)
    w[44] = 1 << 61
    yield "tfee", proof, w
    w = list(words)
    w[50] = 1 << 48
    yield "tlimb", proof, w
    for i in range(n):
        b = bytearray(proof)
        at = rng.randrange(5, 6000) if i % 2 else rng.randrange(5, len(b))
        b[at] ^= 1 << rng.randrange(8)
        yield f"t{i:04d}", bytes(b), words


def cls(reason):
    if reason is None:
        return "ok"
    if reason == "words":
        return "words"
    return "encoding" if reason.startswith("encoding") or reason == "shape" else "proof"


def rust_cls(line):
    parts = line.split()
    if parts[1] == "ok":
        return "ok"
    return {"Words": "words", "Encoding": "encoding"}.get(parts[2], "proof")


def main():
    if len(sys.argv) < 2:
        print(__doc__.strip(), file=sys.stderr)
        sys.exit(2)
    n = int(sys.argv[2]) if len(sys.argv) > 2 else 48
    rng = random.Random(8)
    cases = list(mutants(n, rng)) + list(transfer_cases(max(n // 4, 4), rng))
    with tempfile.TemporaryDirectory() as d:
        for name, proof, words in cases:
            open(os.path.join(d, name + ".bin"), "wb").write(proof)
            open(os.path.join(d, name + ".words"), "w").write(" ".join(map(str, words)))
        out = subprocess.run([sys.argv[1], d], capture_output=True, text=True, check=True)
    rust = {l.split()[0]: rust_cls(l) for l in out.stdout.splitlines()}
    bad = 0
    for name, proof, words in cases:
        ours = cls(check_transfer(proof, words) if len(words) == 80 else check(proof, words))
        pinned = name in SLOTS or name == "transfer"
        if ours != rust.get(name) or (pinned and ours != "ok"):
            print(f"DISAGREE {name}: reference {ours}, gate {rust.get(name)}")
            bad += 1
    accepted = sum(1 for v in rust.values() if v == "ok")
    print(f"{len(cases)} cases, {accepted} accepted, {bad} disagreements")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
