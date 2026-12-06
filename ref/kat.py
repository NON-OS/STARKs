# NONOS Operating System (AGPL-3.0-or-later)
"""Known answers: the reference verifier must draw, challenge by challenge,
the values the Rust transcript drew (`emit_kat8`) for each pinned proof.

    python3 ref/kat.py

Checks spec/attest8/<slot>/kat.txt for every slot that has one; exits 1 at
the first value that differs, naming it."""

import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from verify8 import check  # noqa: E402

SPEC = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "spec", "attest8")


def replay(slot):
    d = os.path.join(SPEC, slot)
    proof = open(os.path.join(d, "proof.bin"), "rb").read()
    words = json.load(open(os.path.join(d, "publics.json")))["publics"]
    lines = []
    verdict = check(proof, words, rec=lambda n, v: lines.append(" ".join([n, *map(str, v)])))
    return verdict, lines


def main():
    slots = [s for s in sorted(os.listdir(SPEC))
             if os.path.exists(os.path.join(SPEC, s, "kat.txt"))]
    if not slots:
        sys.exit("no kat.txt under spec/attest8")
    for slot in slots:
        want = open(os.path.join(SPEC, slot, "kat.txt")).read().splitlines()
        verdict, got = replay(slot)
        for i, (w, g) in enumerate(zip(want, got)):
            if w != g:
                sys.exit(f"{slot}: draw {i} differs\n  rust      {w}\n  reference {g}")
        if len(want) != len(got) or verdict is not None:
            sys.exit(f"{slot}: {len(got)} draws of {len(want)}, verdict {verdict}")
        print(f"{slot}: {len(want)} draws agree, proof accepted")


if __name__ == "__main__":
    main()
