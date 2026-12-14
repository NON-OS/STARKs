# NONOS Operating System (AGPL-3.0-or-later)
"""The Yul verifier end to end (src/T1VerifierYul.sol over its parts, T2 with NONOS_SET=t2) on the
pinned T1 proof: accepted, its gas and EIP-7623 total reported, and a flipped byte refused."""

import os
import boa
import pytest
from evm import ROOT, X, deploy, gas
from t1shape import AT_LAST, HEAD, WORDS, regions

SPEC = os.path.join(ROOT, "..", "spec", X.lower())


def proof():
    return open(os.path.join(SPEC, "proof.bin"), "rb").read()



@pytest.fixture(scope="module")
def yul_verifier():
    from evm import deploy_args
    from evm import yul_parts
    return deploy_args(f"src/{X}VerifierYul.sol", f"{X}VerifierYul", [[p.address for p in yul_parts()]])


def test_the_yul_verifier_accepts_and_costs(yul_verifier):
    import json
    from eth_abi import encode
    pr = proof()
    words = json.load(open(os.path.join(SPEC, "words.json")))["words"]
    assert yul_verifier.verify(pr, words)
    e = gas(yul_verifier)
    from eth_utils import keccak
    data = keccak(f"verify(bytes,uint256[{WORDS}])".encode())[:4] + encode(["bytes", f"uint256[{WORDS}]"], [pr, words])
    z = data.count(0)
    total = 21000 + max(4 * z + 16 * (len(data) - z) + e, 10 * z + 40 * (len(data) - z))
    print(f"\n{X} verify, Yul: E {e}, EIP-7623 total {total}")


@pytest.mark.parametrize("at", [5, 100, 2000, 2700, 2900, HEAD - 3, 20000, 45000, -1])
def test_the_yul_verifier_refuses_a_flipped_byte(yul_verifier, at):
    import json
    words = json.load(open(os.path.join(SPEC, "words.json")))["words"]
    bad = bytearray(proof())
    bad[at] ^= 1
    with boa.reverts():
        yul_verifier.verify(bytes(bad), words)


def test_the_yul_verifier_refuses_one_note_spent_twice(yul_verifier):
    """spec/t2-same-note: a valid proof of two equal nullifiers, refused by its words."""
    import json
    if X != "T2":
        pytest.skip("pinned at T2")
    same = os.path.join(SPEC + "-same-note")
    pr = open(os.path.join(same, "proof.bin"), "rb").read()
    words = json.load(open(os.path.join(same, "words.json")))["words"]
    assert words[24:28] == words[28:32]
    with boa.reverts():
        yul_verifier.verify(pr, words)
