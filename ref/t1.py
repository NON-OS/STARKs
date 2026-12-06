# NONOS Operating System (AGPL-3.0-or-later)
"""Verify the pinned T1 transfer proof (spec/t1) with the reference verifier:
compact wire, 25-byte Keccak digests, the T1 set. The proof is accepted,
every challenge drawn equals kat.txt, and a byte flipped in each part of it
(head, openings, multiproofs, the end) is refused; exits 1 otherwise.

    python3 ref/t1.py"""

import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import compact  # noqa: E402
import stark  # noqa: E402
from transfer_air import TransferAir  # noqa: E402
from verify8 import params  # noqa: E402

SPEC = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "spec", "t1")
T1 = {"log_blowup": 6, "queries": 26, "query_grind": 24, "commit_grind": 20,
      "deep_grind": 20, "final_log": 6, "log_arity": 1, "digest_bytes": 25}


def shape():
    return {k: int(v) for k, v in (ln.split() for ln in open(os.path.join(SPEC, "shape.txt")))}


def check(proof, words, rec=lambda name, v: None):
    """None on acceptance, else the refusal."""
    p = {**params(), **T1}
    try:
        air = TransferAir(words)
    except ValueError:
        return "words"
    try:
        pr = compact.decode(proof, air, p, shape(), p["digest_bytes"])
    except ValueError as e:
        return "encoding: " + str(e)
    return stark.verify(air, pr, p, rec)


def main():
    proof = open(os.path.join(SPEC, "proof.bin"), "rb").read()
    words = json.load(open(os.path.join(SPEC, "words.json")))["words"]
    got = []
    verdict = check(proof, words, lambda n, v: got.append(" ".join([n, *map(str, v)])))
    print("ok" if verdict is None else "refused: " + verdict)
    want = open(os.path.join(SPEC, "kat.txt")).read().splitlines()
    if want != got:
        sys.exit("the draws differ from kat.txt")
    print(f"{len(want)} draws agree")
    for at in (5, 40, 1000, len(proof) // 3, len(proof) // 2, len(proof) - 30, len(proof) - 1):
        bad = bytearray(proof)
        bad[at] ^= 1
        if check(bytes(bad), words) is None:
            sys.exit(f"a flip at byte {at} is accepted")
    print("tampering refused")
    sys.exit(0 if verdict is None else 1)


if __name__ == "__main__":
    main()
