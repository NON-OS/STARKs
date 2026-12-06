# NONOS Operating System (AGPL-3.0-or-later)
"""The Vyper multiproofs (vyper/t1_merkle.vy) on the pinned T1 proof: all five
trees reach their roots, each query's leaf offset is where the reference's
compact decoder reads it, and a flipped leaf, digest or root, a cut proof or
a byte too many is refused. Execution gas is reported."""
import json
import os
import sys

import boa
import pytest
from t1shape import FIRST, HEAD, Q, TREES

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SPEC = os.path.join(ROOT, "..", "spec", "t1")
POS = [int(ln.split()[1]) for ln in open(os.path.join(SPEC, "kat.txt")) if ln.startswith("position")]


def proof():
    return open(os.path.join(SPEC, "proof.bin"), "rb").read()


@pytest.fixture(scope="module")
def merkle():
    return boa.load(os.path.join(ROOT, "vyper", "t1_merkle.vy"))


def test_the_trees_reach_their_roots(merkle):
    sys.path.insert(0, os.path.join(ROOT, "..", "ref"))
    from field import P  # noqa: F401
    pr = proof()
    out = merkle.check(pr, POS)
    print(f"\nT1 multiproofs: {merkle._computation.get_gas_used()} gas")
    # The trace leaf of query k: its salt and 51 values, read where the
    # contract says, hash as the reference's decoder hashed them.
    words = json.load(open(os.path.join(SPEC, "words.json")))["words"]
    import compact  # noqa: E402
    from t1 import T1, params, shape  # noqa: E402
    from transfer_air import TransferAir  # noqa: E402
    dec = compact.decode(pr, TransferAir(words), {**params(), **T1}, shape(), 25)
    for k, q in enumerate(dec["queries"]):
        salt, row, _ = q["trace"]
        at = out[k]
        got = [int.from_bytes(pr[at + 8 * i:at + 8 * i + 8], "big") for i in range(2 + len(row))]
        assert got == list(salt) + list(row)
        salt, vals, _ = q["fri"][-1]
        at = out[(TREES - 1) * Q + k]
        assert int.from_bytes(pr[at + 16:at + 24], "big") == vals[0][0]
    assert out[FIRST] == HEAD and all(out[FIRST + t] == min(out[Q * t:Q * t + Q]) for t in range(TREES))


@pytest.mark.parametrize("at", [HEAD + 8, 20000, 40000, 55000, -1, 10, 2710])
def test_a_flipped_byte_is_refused(merkle, at):
    bad = bytearray(proof())
    bad[at] ^= 1
    with boa.reverts():
        merkle.check(bytes(bad), POS)


def test_a_cut_or_long_proof_is_refused(merkle):
    with boa.reverts():
        merkle.check(proof()[:-1], POS)
    with boa.reverts():
        merkle.check(proof() + b"\x00", POS)
