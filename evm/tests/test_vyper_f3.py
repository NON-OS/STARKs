# NONOS Operating System (AGPL-3.0-or-later)
"""The Vyper field library against the Python reference (ref/field.py) on
random elements and the edges; products and inverses agree."""
import os
import random
import sys

import boa

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "..", "ref"))
from field import P, add3, inv3, mul3, sub3  # noqa: E402


def test_mul_and_inverse_agree_with_the_reference():
    h = boa.load(os.path.join(ROOT, "vyper", "f3_harness.vy"))
    rng = random.Random(3)
    cases = [(P - 1, P - 1, P - 1), (1, 0, 0), (0, 0, 1), (2, P - 2, 5)]
    cases += [tuple(rng.randrange(P) for _ in range(3)) for _ in range(40)]
    for a in cases:
        b = tuple(rng.randrange(P) for _ in range(3))
        assert tuple(h.mul(list(a), list(b))) == mul3(a, b)
        assert tuple(h.inv(list(a))) == inv3(a)


def test_unchecked_arithmetic_holds_at_the_largest_canonical_inputs():
    """mul3, add3 and sub3 skip overflow checks on the bound that every input
    is below p; at p - 1 in every place (and 0 against p - 1) they still
    agree with the reference."""
    h = boa.load(os.path.join(ROOT, "vyper", "f3_harness.vy"))
    top, zero = (P - 1, P - 1, P - 1), (0, 0, 0)
    for a, b in [(top, top), (zero, top), (top, zero), ((P - 1, 0, P - 1), (0, P - 1, 0))]:
        assert tuple(h.mul(list(a), list(b))) == mul3(a, b)
        assert tuple(h.add(list(a), list(b))) == add3(a, b)
        assert tuple(h.sub(list(a), list(b))) == sub3(a, b)
