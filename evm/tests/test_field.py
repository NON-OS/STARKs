# NONOS Operating System (AGPL-3.0-or-later)
"""The Solidity field against Python integers: F_p^3 products, differences and
inverses on edge and random elements."""
import random

from evm import deploy

P = 2**64 - 2**32 + 1


def mul3(a, b):
    c = [0] * 5
    for i in range(3):
        for j in range(3):
            c[i + j] += a[i] * b[j]
    return [(c[0] + 2 * c[3]) % P, (c[1] + 2 * c[4]) % P, c[2] % P]


def test_field_against_integers():
    h, _ = deploy("tests/FieldHarness.sol", "FieldHarness")
    rng = random.Random(8)
    edges = [[0, 0, 0], [1, 0, 0], [P - 1, P - 1, P - 1], [0, 1, 0], [0, 0, 1], [P - 2, 1, P - 1]]
    elems = edges + [[rng.randrange(P) for _ in range(3)] for _ in range(40)]
    for a in elems:
        for b in elems[::7]:
            assert list(h.mul3(a, b)) == mul3(a, b)
            assert list(h.sub3(a, b)) == [(x - y) % P for x, y in zip(a, b)]
        if any(a):
            assert mul3(a, list(h.inv3(a))) == [1, 0, 0]
    x = [0, 1, 0]
    assert mul3(mul3(x, x), x) == [2, 0, 0]
