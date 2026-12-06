# NONOS Operating System (AGPL-3.0-or-later)
"""The Vyper field library against the Python reference (ref/field.py) on
random elements and the edges; products and inverses agree."""
import os
import random
import sys

import boa

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "..", "ref"))
from field import P, inv3, mul3  # noqa: E402


def test_mul_and_inverse_agree_with_the_reference():
    h = boa.load(os.path.join(ROOT, "vyper", "f3_harness.vy"))
    rng = random.Random(3)
    cases = [(P - 1, P - 1, P - 1), (1, 0, 0), (0, 0, 1), (2, P - 2, 5)]
    cases += [tuple(rng.randrange(P) for _ in range(3)) for _ in range(40)]
    for a in cases:
        b = tuple(rng.randrange(P) for _ in range(3))
        assert tuple(h.mul(list(a), list(b))) == mul3(a, b)
        assert tuple(h.inv(list(a))) == inv3(a)
