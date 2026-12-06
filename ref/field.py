# NONOS Operating System (AGPL-3.0-or-later)
"""Goldilocks p = 2^64 - 2^32 + 1 and its cubic extension F_p[X]/(X^3 - 2).

A base element is a Python int in [0, p). An extension element is a tuple
(c0, c1, c2) meaning c0 + c1 X + c2 X^2."""

P = 0xFFFFFFFF00000001
GENERATOR = 7
TWO_ADICITY = 32
NONRESIDUE = 2


def inv(a):
    assert a % P, "zero has no inverse"
    return pow(a, P - 2, P)


def root_of_unity(k):
    """A primitive 2^k-th root of unity, the engine's: 7^((p-1)/2^k)."""
    assert k <= TWO_ADICITY
    return pow(GENERATOR, (P - 1) >> k, P)


ZERO3 = (0, 0, 0)
ONE3 = (1, 0, 0)


def base(a):
    return (a % P, 0, 0)


def add3(a, b):
    return tuple((x + y) % P for x, y in zip(a, b))


def sub3(a, b):
    return tuple((x - y) % P for x, y in zip(a, b))


def scale3(a, s):
    return tuple(x * s % P for x in a)


def mul3(a, b):
    a0, a1, a2 = a
    b0, b1, b2 = b
    w = NONRESIDUE
    return ((a0 * b0 + w * (a1 * b2 + a2 * b1)) % P,
            (a0 * b1 + a1 * b0 + w * a2 * b2) % P,
            (a0 * b2 + a1 * b1 + a2 * b0) % P)


def pow3(a, e):
    r = ONE3
    while e:
        if e & 1:
            r = mul3(r, a)
        a = mul3(a, a)
        e >>= 1
    return r


def inv3(a):
    """a^(p^3 - 2): the inverse of a nonzero element."""
    assert a != ZERO3, "zero has no inverse"
    return pow3(a, P ** 3 - 2)


def horner3(coeffs, x):
    """Σ coeffs[i] x^i for extension coefficients at an extension point."""
    acc = ZERO3
    for c in reversed(coeffs):
        acc = add3(mul3(acc, x), c)
    return acc
