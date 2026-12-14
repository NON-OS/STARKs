# NONOS Operating System (AGPL-3.0-or-later)
"""The T2 composition parts in Yul against the Python reference: random points, out of
domain values, challenges and public words, with and without an asset. Runs with
NONOS_SET=t2."""
import os
import random
import sys

import pytest
from evm import ROOT, X, YUL_PARTS, deploy
from t1shape import ASSET_AT, SETS, WORDS

sys.path.insert(0, os.path.join(ROOT, "..", "ref"))
from field import P  # noqa: E402
from transfer_air import TransferAir  # noqa: E402
from test_transfer_ood import reference  # noqa: E402

pytestmark = pytest.mark.skipif(X != "T2", reason="the T2 parts only")


def part(name):
    ir, opt = {n: (i, o) for n, i, o in YUL_PARTS}[name]
    return deploy(f"src/{name}.sol", name, via_ir=ir, optimize=opt)[0]


def flat(xs):
    return [c for x in xs for c in x]


@pytest.mark.parametrize("trial", range(6))
def test_the_composition_parts_agree_with_the_reference(trial):
    rng = random.Random(1234 + trial)
    words = [rng.randrange(1 << 61) for _ in range(WORDS)]
    asset = [rng.randrange(1 << 56), rng.randrange(1 << 56), rng.randrange(1 << 48)]
    words[ASSET_AT:ASSET_AT + 3] = [0, 0, 0] if trial % 2 else asset

    def r3():
        return tuple(rng.randrange(P) for _ in range(3))
    z, alpha = r3(), r3()
    tz, tgz = [r3() for _ in range(51)], [r3() for _ in range(51)]
    per = list(part("T2Periodic").periodic(list(z)))
    lanes = [list(part(f"T2Lane{k}").lane(flat(tz), flat(tgz), per)) for k in range(2)]
    acc, pw = part("T2Transitions").transitions(lanes[0], lanes[1], per, flat(tz), flat(tgz), list(alpha))
    sets = [0] * (3 * SETS)
    for k in range(1, 5):
        sets, pw = part(f"T2Rules{k}").part(flat(tz), flat(tgz), words, list(alpha), pw, sets)
    i1 = list(part("T2Inverses1").inverses(list(z)))
    i2 = list(part("T2Inverses2").inverses(list(z)))
    h = part("T2Rest").rest(list(z), flat(tz), list(acc), list(sets), list(pw), i1, i2)
    assert tuple(h) == reference(TransferAir(words), z, tz, tgz, alpha)
