# NONOS Operating System (AGPL-3.0-or-later)
"""The on-chain verifier against the Rust engine: the pinned proof at the
measurement set verifies, its execution gas and calldata are reported, and a
moved word or a flipped byte is refused."""
import json
import os

from evm import ROOT, deploy, gas

SPEC = os.path.join(ROOT, "..", "spec", "evm8", "attest")


def pinned():
    proof = open(os.path.join(SPEC, "proof.bin"), "rb").read()
    words = json.load(open(os.path.join(SPEC, "publics.json")))["publics"]
    return proof, words


def test_pinned_proof_verifies_and_reports_gas():
    v, size = deploy("src/Attest8Verifier.sol", "Attest8Verifier")
    proof, words = pinned()
    assert v.verify(proof, words)
    nonzero = sum(1 for x in proof if x)
    print(f"\nexecution gas {gas(v)}, proof {len(proof)} bytes ({nonzero} nonzero), code {size} bytes")


def test_tampering_is_refused():
    v, _ = deploy("src/Attest8Verifier.sol", "Attest8Verifier")
    proof, words = pinned()
    moved = list(words)
    moved[2] = (moved[2] + 1) % (2**64 - 2**32 + 1)
    assert not v.verify(proof, moved)
    for at in (5, 100, 1200, len(proof) // 2, len(proof) - 3):
        b = bytearray(proof)
        b[at] ^= 0x10
        assert not v.verify(bytes(b), words), at
    assert not v.verify(proof[:-1], words)
