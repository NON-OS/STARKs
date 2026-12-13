# NONOS Operating System (AGPL-3.0-or-later)
"""The T1 entry (vyper/t1_entry.vy) in front of the Yul verifier: constructed
on the honest verifier and parts, it accepts the pinned proof and refuses a
flipped byte; it cannot be constructed on a contract that answers true to
anything, standing in for the verifier or for any part, nor on a verifier
wired to other parts; no admitted contract can self-destruct; and one proof
has one calldata: non-zero padding, trailing bytes and a moved offset are
refused."""

import json
import os

import boa
import pytest
from eth_abi import encode as abi_encode
from eth_utils import keccak
from evm import ROOT, X, deploy_args, gas, yul_parts

SPEC = os.path.join(ROOT, "..", "spec", X.lower())
ENTRY = os.path.join(ROOT, "vyper", f"{X.lower()}_entry.vy")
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
    verifier = deploy_args(f"src/{X}VerifierYul.sol", f"{X}VerifierYul", [parts])
    return verifier, parts


def test_the_entry_accepts_the_proof_and_refuses_a_flip(honest):
    verifier, parts = honest
    entry = boa.load(ENTRY, verifier.address, parts)
    pr = open(os.path.join(SPEC, "proof.bin"), "rb").read()
    assert entry.verify(pr, words())
    print(f"\n{X} verify through the entry: E {gas(entry)}")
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
    rewired = deploy_args(f"src/{X}VerifierYul.sol", f"{X}VerifierYul", [swapped])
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


def raw(entry, data):
    """The entry run on raw calldata: (success, its bool) as the EVM gives it."""
    try:
        c = boa.env.raw_call(entry.address, data=data)
    except Exception:
        return False, False
    return c.is_success, c.is_success and int.from_bytes(c.output, "big") == 1


def test_one_calldata_for_one_proof(honest):
    verifier, parts = honest
    entry = boa.load(ENTRY, verifier.address, parts)
    user = os.path.join(ROOT, "..", "spec", "t1-user") if X == "T1" else SPEC
    pr = open(os.path.join(user, "proof.bin"), "rb").read()
    ws = json.load(open(os.path.join(user, "words.json")))["words"]
    assert len(pr) % 32 != 0, "the user proof leaves padding to test"
    sel = keccak(f"verify(bytes,uint256[{len(ws)}])".encode())[:4]
    good = sel + abi_encode(["bytes", f"uint256[{len(ws)}]"], [pr, ws])
    assert raw(entry, good) == (True, True)
    end = 4 + 64 + 32 * len(ws) + len(pr)
    padded = bytearray(good)
    padded[end] = 1
    assert not raw(entry, bytes(padded))[0], "a non-zero padding byte"
    assert not raw(entry, good + b"\x00")[0], "a byte after the proof"
    assert not raw(entry, good + bytes(32))[0], "a word after the proof"
    moved = bytearray(good)
    moved[4 + 31] += 32
    assert not raw(entry, bytes(moved))[0], "a proof offset not the canonical one"
    assert not raw(entry, good[:-1])[0], "a cut padding"
