# NONOS Operating System (AGPL-3.0-or-later)
"""Gas measured as a transaction pays it (conftest.py): a verify costs the
same on its first and its second call, every part cold both times, alone and
through the entry. Where titanoboa keeps what a call warmed, the second call
reads 2,500 lower for each part."""

import json
import os

import boa
from evm import ROOT, X, deploy_args, gas, yul_parts

SPEC = os.path.join(ROOT, "..", "spec", X.lower())


def twice(contract, *args):
    out = []
    for _ in range(2):
        assert contract.verify(*args)
        out.append(gas(contract))
    return out


def test_a_verify_costs_the_same_twice():
    pr = open(os.path.join(SPEC, "proof.bin"), "rb").read()
    words = json.load(open(os.path.join(SPEC, "words.json")))["words"]
    parts = [p.address for p in yul_parts()]
    verifier = deploy_args(f"src/{X}VerifierYul.sol", f"{X}VerifierYul", [parts])
    alone = twice(verifier, pr, words)
    entry = boa.load(os.path.join(ROOT, "vyper", f"{X.lower()}_entry.vy"), verifier.address, parts)
    through = twice(entry, pr, words)
    print(f"\n{X} verify twice, Yul alone: {alone}; through the entry: {through}")
    assert alone[0] == alone[1]
    assert through[0] == through[1]
