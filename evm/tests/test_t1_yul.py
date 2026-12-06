# NONOS Operating System (AGPL-3.0-or-later)
"""The Yul measurement parts (src/T1*.sol) beside their Vyper counterparts on
the pinned T1 proof: the same output, the same refusals, and both gas
figures reported."""
import os

import boa
import pytest

from evm import ROOT, deploy, gas

SPEC = os.path.join(ROOT, "..", "spec", "t1")
POS = [int(ln.split()[1]) for ln in open(os.path.join(SPEC, "kat.txt")) if ln.startswith("position")]


def proof():
    return open(os.path.join(SPEC, "proof.bin"), "rb").read()


@pytest.fixture(scope="module")
def merkle():
    yul, size = deploy("src/T1Merkle.sol", "T1Merkle")
    return yul, size, boa.load(os.path.join(ROOT, "vyper", "t1_merkle.vy"))


def test_the_multiproofs_agree_and_cost(merkle):
    yul, size, vy = merkle
    a = yul.check(proof(), POS)
    ga = gas(yul)
    b = vy.check(proof(), POS)
    gb = vy._computation.get_gas_used()
    assert list(a) == list(b)
    print(f"\nmultiproofs: Yul {ga} gas ({size} B), Vyper {gb} gas, Vyper / Yul {gb / ga:.2f}")


@pytest.mark.parametrize("at", [3010, 20000, 40000, 64000, 64673, 10, 2710])
def test_a_flipped_byte_is_refused(merkle, at):
    bad = bytearray(proof())
    bad[at] ^= 1
    with boa.reverts():
        merkle[0].check(bytes(bad), POS)


def test_a_cut_or_long_proof_is_refused(merkle):
    for bad in (proof()[:-1], proof() + b"\x00"):
        with boa.reverts():
            merkle[0].check(bad, POS)
