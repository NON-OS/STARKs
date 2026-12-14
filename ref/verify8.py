# NONOS Operating System (AGPL-3.0-or-later)
"""Verify a format 8 attestation proof with the reference verifier.

    python3 ref/verify8.py <proof.bin> <publics.json>

Prints `ok` and exits 0 on acceptance; prints the refusal and exits 1
otherwise. Parameters and caps are read from spec/format8/params.txt."""

import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import stark  # noqa: E402
import wire  # noqa: E402
from attest import AttestAir  # noqa: E402

KEYS = {"log_blowup": "log_blowup", "queries": "queries", "query_grind": "query_grind",
        "commit_grind": "commit_grind", "deep_grind": "deep_grind",
        "final_log": "final_log", "log_arity": "merkle_log_arity",
        "max_log_rows": "max_log_rows", "max_log_domain": "max_log_domain",
        "max_degree": "max_degree", "max_constraints": "max_constraints",
        "max_row_set_rows": "max_row_set_rows", "pair_gammas": "pair_gammas"}


def params(path=None):
    path = path or os.path.join(os.path.dirname(os.path.abspath(__file__)), "..",
                                "spec", "format8", "params.txt")
    kv = {}
    for line in open(path):
        if "=" in line and not line.lstrip().startswith("#"):
            k, v = line.split("=", 1)
            kv[k.strip()] = v.strip()
    return {k: int(kv[src]) for k, src in KEYS.items()}


def check(proof: bytes, words, p=None, rec=lambda name, v: None):
    """None on acceptance, else the refusal. `rec` sees every challenge."""
    p = p or params()
    try:
        air = AttestAir(words)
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
    if len(sys.argv) != 3:
        print(__doc__.strip(), file=sys.stderr)
        sys.exit(2)
    proof = open(sys.argv[1], "rb").read()
    words = json.load(open(sys.argv[2]))["publics"]
    r = check(proof, words)
    print("ok" if r is None else "refused: " + r)
    sys.exit(0 if r is None else 1)


if __name__ == "__main__":
    main()
