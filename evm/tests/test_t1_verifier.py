# NONOS Operating System (AGPL-3.0-or-later)
"""The T1 verifier end to end (vyper/t1_verifier.vy and its seventeen parts) on
the pinned T1 proof: it is accepted, a flipped byte anywhere or a changed
word is refused. Reports E, the execution gas of one verify call, and the
total at EIP-7623, 21000 + max(4z + 16n + E, 10z + 40n), for the call's
calldata (z zero bytes, n nonzero)."""
import json
import os

import boa
from t1shape import WORDS
import pytest
from eth_abi import encode

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SPEC = os.path.join(ROOT, "..", "spec", "t1")
PARTS = ["t1_replay", "t1_merkle", "t1_rows", "t1_deep", "t1_fri", "t1_last", "periodic_at", "p2_lane0",
         "p2_lane1", "transitions", "rules_part1", "rules_part2", "rules_part3", "rules_part4",
         "divisors_inv1", "divisors_inv2", "divisors"]


@pytest.fixture(scope="module")
def verifier():
    parts = [boa.load(os.path.join(ROOT, "vyper", f"{n}.vy")).address for n in PARTS]
    return boa.load(os.path.join(ROOT, "vyper", "t1_verifier.vy"), parts)


def pinned():
    proof = open(os.path.join(SPEC, "proof.bin"), "rb").read()
    return proof, json.load(open(os.path.join(SPEC, "words.json")))["words"]


def test_the_pinned_proof_is_accepted(verifier):
    proof, words = pinned()
    assert verifier.verify(proof, words)
    e = verifier._computation.get_gas_used()
    data = bytes.fromhex("00000000") + encode(["bytes", f"uint256[{WORDS}]"], [proof, words])
    z = data.count(0)
    n = len(data) - z
    total = 21000 + max(4 * z + 16 * n + e, 10 * z + 40 * n)
    print(f"\nT1 verify: E {e}, calldata {len(data)} B ({z} zero), total at EIP-7623 {total}")


@pytest.mark.parametrize("at", [5, 100, 2000, 2700, 2900, 4310, 20000, 45000, -1])
def test_a_flipped_byte_is_refused(verifier, at):
    proof, words = pinned()
    bad = bytearray(proof)
    bad[at] ^= 1
    with boa.reverts():
        verifier.verify(bytes(bad), words)


@pytest.mark.parametrize("i", [0, 11, 44, 48, 65])
def test_a_changed_word_is_refused(verifier, i):
    proof, words = pinned()
    w = list(words)
    w[i] = (w[i] + 1) % (2**61)
    with boa.reverts():
        verifier.verify(proof, w)


def test_the_parts_are_public(verifier):
    """The pool can read every part's address, to check its code hash."""
    for i in range(17):
        assert verifier.PARTS(i) != "0x0000000000000000000000000000000000000000"
