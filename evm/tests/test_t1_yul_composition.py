# NONOS Operating System (AGPL-3.0-or-later)
"""The Yul composition parts (src/T1Rules*, T1Transitions, T1Periodic, T1Inverses*,
T1Rest) beside their Vyper counterparts on random inputs: the same output, and both gas
figures reported."""

import os
import boa
import pytest
from evm import ROOT, RULES, deploy, gas
from t1shape import ASSET_AT, AT_LAST, HEAD, SETS, WORDS, regions

SPEC = os.path.join(ROOT, "..", "spec", "t1")


def test_the_rules_agree_and_cost():
    import random
    P = 2**64 - 2**32 + 1
    rng = random.Random(3)
    yul = [deploy(f"src/T1Rules{k}.sol", f"T1Rules{k}", via_ir=False, optimize=False)[0] for k in range(1, RULES + 1)]
    vy = [boa.load(os.path.join(ROOT, "vyper", f"rules_part{k}.vy")) for k in range(1, 5)]
    for asset in ([7, 8, 9], [0] * 3):
        words = [rng.randrange(1 << 61) for _ in range(WORDS)]
        words[ASSET_AT:ASSET_AT + 3] = asset
        tz, tgz = [rng.randrange(P) for _ in range(153)], [rng.randrange(P) for _ in range(153)]
        alpha, pw = [rng.randrange(P) for _ in range(3)], [rng.randrange(P) for _ in range(3)]
        out, g = [], []
        for parts in (yul, vy):
            sets, p, total = [0] * (3 * SETS), pw, 0
            for c in parts:
                sets, p = c.part(tz, tgz, words, alpha, p, sets)
                sets, p = list(sets), list(p)
                total += gas(c)
            out.append((sets, p))
            g.append(total)
        assert out[0] == out[1]
        print(f"\nrow rules: Yul {g[0]} gas, Vyper {g[1]} gas, Vyper / Yul {g[1] / g[0]:.2f}")


def test_the_transitions_agree_and_cost():
    import random
    P = 2**64 - 2**32 + 1
    rng = random.Random(5)
    yul = [deploy(f"src/{n}.sol", n, via_ir=False, optimize=False)[0] for n in ("T1Lane0", "T1Lane1", "T1Transitions")]
    vy = [boa.load(os.path.join(ROOT, "vyper", f"{n}.vy")) for n in ("p2_lane0", "p2_lane1", "transitions")]
    tz, tgz, per, alpha = ([rng.randrange(P) for _ in range(n)] for n in (153, 153, 42, 3))
    out, g = [], []
    for l0, l1, t in (yul, vy):
        a, b = list(l0.lane(tz, tgz, per)), list(l1.lane(tz, tgz, per))
        acc, pw = t.transitions(a, b, per, tz, tgz, alpha)
        out.append((a, b, list(acc), list(pw)))
        g.append(gas(l0) + gas(l1) + gas(t))
    assert out[0] == out[1]
    print(f"\ntransitions: Yul {g[0]} gas, Vyper {g[1]} gas, Vyper / Yul {g[1] / g[0]:.2f}")


def test_the_periodic_columns_and_divisors_agree_and_cost():
    import random
    P = 2**64 - 2**32 + 1
    rng = random.Random(8)
    yp = deploy("src/T1Periodic.sol", "T1Periodic", via_ir=False, optimize=False)[0]
    vp = boa.load(os.path.join(ROOT, "vyper", "periodic_at.vy"))
    yd = [deploy(f"src/{n}.sol", n, via_ir=False, optimize=False)[0] for n in ("T1Inverses1", "T1Inverses2", "T1Rest")]
    vd = [boa.load(os.path.join(ROOT, "vyper", f"{n}.vy")) for n in ("divisors_inv1", "divisors_inv2", "divisors")]
    z, tz, acc, sets, pw = ([rng.randrange(P) for _ in range(n)] for n in (3, 153, 3, 3 * SETS, 3))
    assert list(yp.periodic(z)) == list(vp.periodic(z))
    print(f"\nperiodic: Yul {gas(yp)} gas, Vyper {gas(vp)} gas, Vyper / Yul {gas(vp) / gas(yp):.2f}")
    out, g = [], []
    for i1, i2, rest in (yd, vd):
        a, b = list(i1.inverses(z)), list(i2.inverses(z))
        out.append((a, b, list(rest.rest(z, tz, acc, sets, pw, a, b))))
        g.append(gas(i1) + gas(i2) + gas(rest))
    assert out[0] == out[1]
    print(f"divisors: Yul {g[0]} gas, Vyper {g[1]} gas, Vyper / Yul {g[1] / g[0]:.2f}")
