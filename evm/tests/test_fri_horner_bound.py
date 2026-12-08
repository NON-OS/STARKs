# NONOS Operating System (AGPL-3.0-or-later)
"""The Horner of the Yul FRI fold (ci/gen_yul_fri.py, horner_plan) at its
worst-case inputs: every slot at its bound less one, r at p - 1 in each
coordinate. Each step is evaluated as the Yul evaluates it, on unbounded
integers: every product, doubling and sum must stay below 2^256, and the
fold must equal the reference over F_p[X]/(X^3 - 2), p = 2^64 - 2^32 + 1."""
import importlib
import os
import random
import sys

CI = os.path.realpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "ci"))


def from_ci(*names):
    """Import names from ci/ with ci/ modules of the same name as a test
    helper (t1shape) set aside, then put the helpers back, so neither
    shadows the other for the tests collected after this one."""
    shared = {f[:-3] for f in os.listdir(CI) if f.endswith(".py")}
    aside = {n: sys.modules.pop(n) for n in list(sys.modules) if n in shared}
    sys.path.insert(0, CI)
    try:
        return [importlib.import_module(n) for n in names]
    finally:
        sys.path.remove(CI)
        for n in shared:
            sys.modules.pop(n, None)
        sys.modules.update(aside)


gen_yul_fri, vyq_fold = from_ci("gen_yul_fri", "vyq_fold")

P = 2**64 - 2**32 + 1
WORD = 1 << 256


def word(v):
    assert 0 <= v < WORD, f"{v.bit_length()} bits"
    return v


def step(e, r, reduce):
    """mul3 as the Yul writes it, each intermediate checked below 2^256."""
    (a0, a1, a2), (b0, b1, b2) = e, r
    m = lambda x, y: word(x * y)
    c0 = word(m(a0, b0) + word(2 * word(m(a1, b2) + m(a2, b1))))
    c1 = word(word(m(a0, b1) + m(a1, b0)) + word(2 * m(a2, b2)))
    c2 = word(word(m(a0, b2) + m(a1, b1)) + m(a2, b0))
    return [c % P for c in (c0, c1, c2)] if reduce else [c0, c1, c2]


def fold(g, r, plan):
    """The Yul Horner and the division by 8; g[j] the three coordinates of
    coefficient j."""
    e = list(g[7])
    for j, reduce in zip(reversed(range(7)), plan):
        e = [word(t + x) for t, x in zip(step(e, r, reduce), g[j])]
    return [word(x) * vyq_fold.INV8 % P for x in e]


def reference(g, r):
    """sum_j g_j r^j / 8 in F_p[X]/(X^3 - 2)."""
    def mul(a, b):
        return [(a[0] * b[0] + 2 * (a[1] * b[2] + a[2] * b[1])) % P,
                (a[0] * b[1] + a[1] * b[0] + 2 * a[2] * b[2]) % P,
                (a[0] * b[2] + a[1] * b[1] + a[2] * b[0]) % P]
    acc = [0, 0, 0]
    for j in reversed(range(8)):
        acc = [(x + y) % P for x, y in zip(mul(acc, r), g[j])]
    return [x * vyq_fold.INV8 % P for x in acc]


def slot_bound():
    _, bound, _ = gen_yul_fri.dft([])
    return max(bound.values())


def test_worst_case_inputs_stay_below_2_256():
    b = slot_bound()
    top = b * P - 1
    g = [[top] * 3 for _ in range(8)]
    r = [P - 1] * 3
    assert fold(g, r, gen_yul_fri.horner_plan(b)) == reference(g, r)


def test_random_inputs_match_the_reference():
    b, rng = slot_bound(), random.Random(7)
    plan = gen_yul_fri.horner_plan(b)
    for _ in range(2000):
        g = [[rng.randrange(b * P) for _ in range(3)] for _ in range(8)]
        r = [rng.randrange(P) for _ in range(3)]
        assert fold(g, r, plan) == reference(g, r)


def test_without_a_reduction_the_worst_case_overflows():
    b = slot_bound()
    g = [[b * P - 1] * 3 for _ in range(8)]
    try:
        fold(g, [P - 1] * 3, [False] * 7)
    except AssertionError:
        return
    raise AssertionError("seven unreduced steps stayed below 2^256")
