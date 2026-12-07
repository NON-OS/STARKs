# NONOS Operating System (AGPL-3.0-or-later)
"""The Vyper composition at z (vyper/periodic_at.vy, p2_lane0.vy, p2_lane1.vy,
transitions.vy, the rules_part contracts, divisors_inv1.vy, divisors_inv2.vy,
then divisors.vy)
against the Python reference's (ref/stark.py, ref/transfer_air.py) on random
claims and words, for a token and for ETH; its execution gas is reported."""
import os
import random
import sys

import boa

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "..", "ref"))
from field import P, add3, base, inv3, mul3, pow3, root_of_unity, sub3  # noqa: E402
from stark import periodic_at  # noqa: E402
from transfer_air import TransferAir  # noqa: E402
from t1shape import ASSET_AT, LOG_N, Q, SETS, WORDS  # noqa: E402

N, ZK = 1 << LOG_N, 2 * Q + 2  # the zero-knowledge rows at the query count of the shape


def reference(air, z, tz, tgz, alpha):
    g = root_of_unity(LOG_N)
    c = air.eval(tz, tgz, periodic_at(air.periodic(), z, N))
    zg = (1, 0, 0)
    for i in range(N - ZK - 1, N):
        zg = mul3(zg, sub3(z, base(pow(g, i, P))))
    tf = mul3(zg, inv3(sub3(pow3(z, N), (1, 0, 0))))
    pw, h = (1, 0, 0), (0, 0, 0)
    for v in c:
        h, pw = add3(h, mul3(mul3(pw, v), tf)), mul3(pw, alpha)
    zs = []
    for st in air.row_sets():
        q = (1, 0, 0)
        for r in st:
            q = mul3(q, sub3(z, base(pow(g, r, P))))
        zs.append(inv3(q))
    for v, k in zip(air.eval_rows(tz, tgz, None), air.row_constraints()):
        h, pw = add3(h, mul3(mul3(pw, v), zs[k])), mul3(pw, alpha)
    return add3(h, mul3(mul3(pw, tz[50]), inv3(sub3(z, (1, 0, 0)))))


def test_the_composition_at_z_is_the_references():
    per_c = boa.load(os.path.join(ROOT, "vyper", "periodic_at.vy"))
    lanes_c = [boa.load(os.path.join(ROOT, "vyper", f"p2_lane{i}.vy")) for i in (0, 1)]
    a = boa.load(os.path.join(ROOT, "vyper", "transitions.vy"))
    inv = [boa.load(os.path.join(ROOT, "vyper", f"divisors_inv{h}.vy")) for h in (1, 2)]
    b = boa.load(os.path.join(ROOT, "vyper", "divisors.vy"))
    parts = [boa.load(os.path.join(ROOT, "vyper", f"rules_part{k}.vy")) for k in range(1, 5)]
    rng = random.Random(9)
    for asset in ([7, 8, 9], [0] * 3):
        words = [rng.randrange(1 << 61) for _ in range(WORDS)]
        words[ASSET_AT:ASSET_AT + 3] = asset
        air = TransferAir(words)
        r3 = lambda: tuple(rng.randrange(P) for _ in range(3))
        z, alpha = r3(), r3()
        tz, tgz = [r3() for _ in range(51)], [r3() for _ in range(51)]
        flat = lambda xs: [c for x in xs for c in x]
        per = per_c.periodic(list(z))
        gp = per_c._computation.get_gas_used()
        lanes, ga = [], 0
        for c in lanes_c:
            lanes.append(list(c.lane(flat(tz), flat(tgz), list(per))))
            ga += c._computation.get_gas_used()
        acc, pw = a.transitions(lanes[0], lanes[1], list(per), flat(tz), flat(tgz), list(alpha))
        ga += a._computation.get_gas_used()
        sets, gr = [0] * (3 * SETS), 0
        for c in parts:
            sets, pw = c.part(flat(tz), flat(tgz), words, list(alpha), pw, sets)
            gr += c._computation.get_gas_used()
        inverses, gb = [], 0
        for c in inv:
            inverses.append(list(c.inverses(list(z))))
            gb += c._computation.get_gas_used()
        h = b.rest(list(z), flat(tz), list(acc), list(sets), list(pw), inverses[0], inverses[1])
        gb += b._computation.get_gas_used()
        assert tuple(h) == reference(air, z, tz, tgz, alpha)
        print(f"\ncomposition at z: periodic {gp}, transitions {ga}, rules {gr}, divisors {gb} gas")
