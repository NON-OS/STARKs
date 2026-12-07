# NONOS Operating System (AGPL-3.0-or-later)
"""Verify the pinned format 8 transfer proof with the reference verifier and
replay its known answers.

    python3 ref/transfer8.py [proof.bin words.json]

With no arguments, checks spec/transfer8: the proof is accepted and every
challenge drawn equals kat.txt. Exits 1 otherwise."""

import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import stark  # noqa: E402
import wire  # noqa: E402
from transfer_air import TransferAir  # noqa: E402
from transfer_layout import log_rows_for  # noqa: E402
from verify8 import params  # noqa: E402

SPEC = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "spec", "transfer8")


def check(proof, words, rec=lambda name, v: None):
    """None on acceptance, else the refusal."""
    p = params()
    try:
        air = TransferAir(words, log_rows_for(p["queries"]))
    except ValueError:
        return "words"
    d = stark.domains(air, p)
    if d is None:
        return "shape"
    shape = {"width": air.width, "chunks": d["chunks"], "queries": p["queries"],
             "log_l": d["log_l"], "folds": d["folds"], "last": d["last"],
             "log_arity": p["log_arity"]}
    try:
        pr = wire.decode(proof, shape)
    except ValueError as e:
        return "encoding: " + str(e)
    return stark.verify(air, pr, p, rec)


def main():
    a = sys.argv[1:] or [os.path.join(SPEC, "proof.bin"), os.path.join(SPEC, "words.json")]
    proof = open(a[0], "rb").read()
    words = json.load(open(a[1]))["words"]
    got = []
    verdict = check(proof, words, lambda n, v: got.append(" ".join([n, *map(str, v)])))
    print("ok" if verdict is None else "refused: " + verdict)
    if sys.argv[1:]:
        sys.exit(0 if verdict is None else 1)
    want = open(os.path.join(SPEC, "kat.txt")).read().splitlines()
    first = next((i for i, (x, y) in enumerate(zip(want, got)) if x != y), None)
    if first is not None or len(want) != len(got):
        sys.exit(f"draw {first} differs" if first is not None else "draw count differs")
    print(f"{len(want)} draws agree")
    sys.exit(0 if verdict is None else 1)


if __name__ == "__main__":
    main()
