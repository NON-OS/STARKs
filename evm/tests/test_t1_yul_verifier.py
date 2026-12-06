# NONOS Operating System (AGPL-3.0-or-later)
"""The Yul verifier end to end (src/T1VerifierYul.sol over its sixteen parts) on the
pinned T1 proof: accepted, its gas and EIP-7623 total reported, and a flipped byte refused."""

import os
import boa
import pytest
from evm import ROOT, deploy, gas
from t1shape import AT_LAST, HEAD, regions

SPEC = os.path.join(ROOT, "..", "spec", "t1")


def proof():
    return open(os.path.join(SPEC, "proof.bin"), "rb").read()



YUL_PARTS = [("T1Replay", False, True), ("T1Merkle", True, True), ("T1Deep", False, True), ("T1Fri", False, True),
             ("T1Periodic", False, False), ("T1Lane0", False, False), ("T1Lane1", False, False),
             ("T1Transitions", False, False)] + [(f"T1Rules{k}", False, False) for k in range(1, 6)] + [
             ("T1Inverses1", False, False), ("T1Inverses2", False, False), ("T1Rest", False, False)]


@pytest.fixture(scope="module")
def yul_verifier():
    from evm import deploy_args
    parts = [deploy(f"src/{n}.sol", n, via_ir=ir, optimize=opt)[0].address for n, ir, opt in YUL_PARTS]
    return deploy_args("src/T1VerifierYul.sol", "T1VerifierYul", [parts])


def test_the_yul_verifier_accepts_and_costs(yul_verifier):
    import json
    from eth_abi import encode
    pr = proof()
    words = json.load(open(os.path.join(SPEC, "words.json")))["words"]
    assert yul_verifier.verify(pr, words)
    e = gas(yul_verifier)
    data = bytes(4) + encode(["bytes", "uint256[66]"], [pr, words])
    z = data.count(0)
    total = 21000 + max(4 * z + 16 * (len(data) - z) + e, 10 * z + 40 * (len(data) - z))
    print(f"\nT1 verify, Yul: E {e}, EIP-7623 total {total}")


@pytest.mark.parametrize("at", [5, 100, 2000, 2700, 2900, HEAD - 3, 20000, 45000, -1])
def test_the_yul_verifier_refuses_a_flipped_byte(yul_verifier, at):
    import json
    words = json.load(open(os.path.join(SPEC, "words.json")))["words"]
    bad = bytearray(proof())
    bad[at] ^= 1
    with boa.reverts():
        yul_verifier.verify(bytes(bad), words)
