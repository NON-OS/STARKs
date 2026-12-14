# NONOS Operating System (AGPL-3.0-or-later)
"""The Vyper transcript (vyper/t1_replay.vy) on the pinned T1 proof (spec/t1)
draws every challenge kat.txt holds, in order; a changed word, root, claim
or nonce changes the draws or is refused. Its execution gas is reported."""
import json
import os

import boa
import pytest
from t1shape import _C, HEAD

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SPEC = os.path.join(ROOT, "..", "spec", "t1")


def pinned():
    proof = open(os.path.join(SPEC, "proof.bin"), "rb").read()[:HEAD]
    words = json.load(open(os.path.join(SPEC, "words.json")))["words"]
    kat = [ln.split() for ln in open(os.path.join(SPEC, "kat.txt"))]
    return proof, words, kat


def draws(out):
    alpha, z, gammas, betas, pos = out
    got = [["alpha", *alpha], ["z", *z]]
    # gamma a column, gamma'' a chunk, delta, then gamma' a column (kat.txt names
    # gamma' a gamma, as the engine records it).
    at = _C["WIDTH"] + _C["CHUNKS"]
    got += [["delta" if k == at else "gamma", *gammas[3 * k:3 * k + 3]] for k in range(len(gammas) // 3)]
    got += [["beta", *betas[3 * k:3 * k + 3]] for k in range(len(betas) // 3)]
    got += [["position", p] for p in pos]
    return [[n, *map(str, v)] for n, *v in got]


def test_the_transcript_draws_the_known_answers():
    c = boa.load(os.path.join(ROOT, "vyper", "t1_replay.vy"))
    proof, words, kat = pinned()
    assert draws(c.replay(proof, words)) == kat
    print(f"\nT1 transcript replay: {c._computation.get_gas_used()} gas")


@pytest.mark.parametrize("at", [5, 60, 2500, 2700, 2710, 2900, 2998])
def test_a_changed_head_changes_the_draws_or_is_refused(at):
    c = boa.load(os.path.join(ROOT, "vyper", "t1_replay.vy"))
    proof, words, kat = pinned()
    bad = bytearray(proof)
    bad[at] ^= 1
    try:
        assert draws(c.replay(bytes(bad), words)) != kat
    except boa.BoaError:
        pass


def test_words_are_bound_and_checked():
    c = boa.load(os.path.join(ROOT, "vyper", "t1_replay.vy"))
    proof, words, kat = pinned()
    w = list(words)
    w[60] += 1
    try:  # the grinds no longer hold, or the draws differ
        assert draws(c.replay(proof, w))[0] != kat[0]
    except boa.BoaError:
        pass
    for i, v in ((3, 2**64 - 2**32 + 1), (44, 2**61)):
        w = list(words)
        w[i] = v
        with boa.reverts():
            c.replay(proof, w)
