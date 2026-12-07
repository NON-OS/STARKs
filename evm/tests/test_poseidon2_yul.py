# NONOS Operating System (AGPL-3.0-or-later)
"""evm/src/Poseidon2.sol against spec/poseidon2's vectors and ref/shield.py's
tagged sponge; a lane at or above p is refused. Execution gas is reported."""
import json
import os
import random
import sys

import boa
import pytest

from evm import ROOT, deploy, gas

sys.path.insert(0, os.path.join(ROOT, "..", "ref"))
from field import P  # noqa: E402
from shield import sponge  # noqa: E402

VECTORS = json.load(open(os.path.join(ROOT, "..", "spec", "poseidon2", "vectors.json")))


@pytest.fixture(scope="module")
def p2():
    c, size = deploy("src/Poseidon2.sol", "Poseidon2")
    print(f"\nPoseidon2.sol: {size} bytes")
    return c


def test_the_permutation_is_the_vectors(p2):
    for v in VECTORS["permute"]:
        assert list(p2.permute(v["in"])) == v["out"]
    print(f"\none permutation: {gas(p2)} gas")


def test_the_sponge_is_the_references(p2):
    rng = random.Random(8)
    for n in (0, 1, 4, 5, 8, 10):
        for tag in (1, 2, 5):
            xs = [rng.randrange(P) for _ in range(n)]
            assert list(p2.hash(tag, xs)) == sponge(tag, xs)
        print(f"\nH_t of {n} inputs: {gas(p2)} gas")


def test_a_lane_at_or_above_p_is_refused(p2):
    with boa.reverts():
        p2.permute([0] * 7 + [P])
    with boa.reverts():
        p2.hash(1, [P])
    with boa.reverts():
        p2.hash(P, [1])
