# NONOS Operating System (AGPL-3.0-or-later)
"""The T1 entry (vyper/t1_entry.vy) in front of the Yul verifier: constructed
on the honest verifier and parts, it accepts the pinned proof and refuses a
flipped byte; it cannot be constructed on a contract that answers true to
anything, standing in for the verifier or for any part, nor on a verifier
wired to other parts; and no admitted contract can self-destruct."""

import json
import os

import boa
import pytest
from evm import ROOT, deploy_args, gas, yul_parts

SPEC = os.path.join(ROOT, "..", "spec", "t1")
ENTRY = os.path.join(ROOT, "vyper", "t1_entry.vy")
# Runtime code that returns the word 1 to any call.
YES = bytes.fromhex("600160005260206000f3")


def yes():
    init = bytes.fromhex("600a600c600039600a6000f3") + YES
    addr, _ = boa.env.deploy_code(bytecode=init)
    return addr


def words():
    return json.load(open(os.path.join(SPEC, "words.json")))["words"]


@pytest.fixture(scope="module")
def honest():
    parts = [p.address for p in yul_parts()]
    verifier = deploy_args("src/T1VerifierYul.sol", "T1VerifierYul", [parts])
    return verifier, parts


def test_the_entry_accepts_the_proof_and_refuses_a_flip(honest):
    verifier, parts = honest
    entry = boa.load(ENTRY, verifier.address, parts)
    pr = open(os.path.join(SPEC, "proof.bin"), "rb").read()
    assert entry.verify(pr, words())
    print(f"\nT1 verify through the entry: E {gas(entry)}")
    bad = bytearray(pr)
    bad[-1] ^= 1
    with boa.reverts():
        entry.verify(bytes(bad), words())


def test_a_verifier_answering_true_is_refused(honest):
    _, parts = honest
    with boa.reverts():
        boa.load(ENTRY, yes(), parts)


@pytest.mark.parametrize("i", [0, 1, 7, 14])
def test_a_part_answering_true_is_refused(honest, i):
    verifier, parts = honest
    swapped = list(parts)
    swapped[i] = yes()
    with boa.reverts():
        boa.load(ENTRY, verifier.address, swapped)


def test_a_verifier_wired_to_another_part_is_refused(honest):
    _, parts = honest
    swapped = list(parts)
    swapped[3] = yes()
    rewired = deploy_args("src/T1VerifierYul.sol", "T1VerifierYul", [swapped])
    with boa.reverts():
        boa.load(ENTRY, rewired.address, parts)
    with boa.reverts():
        boa.load(ENTRY, rewired.address, swapped)


def opcodes(code):
    i = 0
    while i < len(code):
        op = code[i]
        yield op
        i += 1 + (op - 0x5F if 0x60 <= op <= 0x7F else 0)


def test_no_admitted_contract_can_self_destruct(honest):
    verifier, parts = honest
    for a in [verifier.address] + parts:
        code = boa.env.get_code(a)
        # The metadata trailer is data, not code: stop at its length prefix.
        body = code[:len(code) - 2 - int.from_bytes(code[-2:], "big")]
        assert 0xFF not in opcodes(body), a
