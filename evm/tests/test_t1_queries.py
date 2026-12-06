# NONOS Operating System (AGPL-3.0-or-later)
"""The Vyper per-query checks (vyper/t1_rows.vy, t1_deep.vy, t1_fri.vy) on the
pinned T1 proof, with the transcript's challenges and the multiproofs'
offsets: DEEP's values pass every fold and the last layer, and a changed
beta, gamma, opened value, last-layer coefficient or a value at or above p is
refused. Execution gas is reported."""
import json
import os

import boa
import pytest
from t1shape import AT_LAST, HEAD, Q, regions

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SPEC = os.path.join(ROOT, "..", "spec", "t1")
P = 2**64 - 2**32 + 1


def load(name):
    return boa.load(os.path.join(ROOT, "vyper", name))


@pytest.fixture(scope="module")
def run():
    proof = open(os.path.join(SPEC, "proof.bin"), "rb").read()
    words = json.load(open(os.path.join(SPEC, "words.json")))["words"]
    alpha, z, gammas, betas, pos = load("t1_replay.vy").replay(proof[:HEAD], words)
    offs = load("t1_merkle.vy").check(proof, pos)
    rows, deep, fri, last = load("t1_rows.vy"), load("t1_deep.vy"), load("t1_fri.vy"), load("t1_last.vy")

    def go(pr=proof, g=gammas, b=betas):
        trace, comp, layers, lastb = regions(pr, offs)
        r = rows.rows(trace, comp, offs, g)
        gas = [rows._computation.get_gas_used()]
        es = deep.deep(pr[:HEAD], pos, z, g, r)[0]
        gas.append(deep._computation.get_gas_used())
        fs = fri.fri(layers, offs, pos, es, b)
        gas.append(fri._computation.get_gas_used())
        assert last.last(lastb, pos, fs)
        gas.append(last._computation.get_gas_used())
        return gas
    return go, proof, offs, list(gammas), list(betas)


def test_the_pinned_proof_passes_deep_and_fri(run):
    go = run[0]
    r, d, f, la = go()
    print(f"\nT1 rows {r}, DEEP {d}, FRI {f}, last layer {la} gas: {r + d + f + la}")


def test_a_changed_challenge_is_refused(run):
    go, _, _, gammas, betas = run
    # A column's gamma, a chunk's and delta.
    for i in (0, 51, 59):
        g = list(gammas)
        g[3 * i] = (g[3 * i] + 1) % P
        with boa.reverts():
            go(g=g)
    for l in range(len(betas) // 3):
        b = list(betas)
        b[3 * l + 1] = (b[3 * l + 1] + 1) % P
        with boa.reverts():
            go(b=b)


def test_a_changed_value_is_refused(run):
    go, proof, offs, _, _ = run
    for t, at in ((0, 16), (0, 16 + 8 * 50), (1, 16 + 8 * 13), (1, 16 + 8 * 26), (2, 40), (3, 200)):
        bad = bytearray(proof)
        bad[offs[Q * t + 3] + at + 7] ^= 1
        with boa.reverts():
            go(pr=bytes(bad))
    bad = bytearray(proof)
    bad[AT_LAST + 7] ^= 1  # the last layer's first coefficient
    with boa.reverts():
        go(pr=bytes(bad))


def test_a_value_at_or_above_p_is_refused(run):
    go, proof, offs, _, _ = run
    for at in (offs[5] + 16, offs[Q + 5] + 24, offs[2 * Q + 5] + 32, 60, AT_LAST):
        bad = bytearray(proof)
        bad[at:at + 8] = (2**64 - 1).to_bytes(8, "big")
        with boa.reverts():
            go(pr=bytes(bad))
