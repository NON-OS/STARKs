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

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SPEC = os.path.join(ROOT, "..", "spec", "t1")
P = 2**64 - 2**32 + 1


def load(name):
    return boa.load(os.path.join(ROOT, "vyper", name))


@pytest.fixture(scope="module")
def run():
    proof = open(os.path.join(SPEC, "proof.bin"), "rb").read()
    words = json.load(open(os.path.join(SPEC, "words.json")))["words"]
    alpha, z, gammas, betas, pos = load("t1_replay.vy").replay(proof[:3002], words)
    offs = load("t1_merkle.vy").check(proof, pos)
    rows, deep, fri = load("t1_rows.vy"), load("t1_deep.vy"), load("t1_fri.vy")

    def go(pr=proof, g=gammas, b=betas):
        r = rows.rows(pr[offs[130]:offs[130] + 11032], pr[offs[131]:offs[131] + 6040], offs, g)
        gas = [rows._computation.get_gas_used()]
        es = deep.deep(pr[:3002], pos, z, g, r)[0]
        gas.append(deep._computation.get_gas_used())
        layers = b"".join(pr[offs[132 + l]:offs[132 + l] + 5416] for l in range(3))
        fri.fri(pr[2802:3002], layers, offs, pos, es, b)
        gas.append(fri._computation.get_gas_used())
        return gas
    return go, proof, offs, list(gammas), list(betas)


def test_the_pinned_proof_passes_deep_and_fri(run):
    go = run[0]
    r, d, f = go()
    print(f"\nT1 rows {r}, DEEP {d}, FRI {f} gas: {r + d + f}")


def test_a_changed_challenge_is_refused(run):
    go, _, _, gammas, betas = run
    for i in (0, 60, 105):
        g = list(gammas)
        g[3 * i] = (g[3 * i] + 1) % P
        with boa.reverts():
            go(g=g)
    for l in range(3):
        b = list(betas)
        b[3 * l + 1] = (b[3 * l + 1] + 1) % P
        with boa.reverts():
            go(b=b)


def test_a_changed_value_is_refused(run):
    go, proof, offs, _, _ = run
    for t, at in ((0, 16), (0, 16 + 8 * 50), (1, 16 + 8 * 13), (1, 16 + 8 * 26), (2, 40), (4, 200)):
        bad = bytearray(proof)
        bad[offs[26 * t + 3] + at + 7] ^= 1
        with boa.reverts():
            go(pr=bytes(bad))
    bad = bytearray(proof)
    bad[2802 + 7] ^= 1  # the last layer's first coefficient
    with boa.reverts():
        go(pr=bytes(bad))


def test_a_value_at_or_above_p_is_refused(run):
    go, proof, offs, _, _ = run
    for at in (offs[5] + 16, offs[26 + 5] + 24, offs[52 + 5] + 32, 60, 2802):
        bad = bytearray(proof)
        bad[at:at + 8] = (2**64 - 1).to_bytes(8, "big")
        with boa.reverts():
            go(pr=bytes(bad))
