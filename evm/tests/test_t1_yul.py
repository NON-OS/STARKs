# NONOS Operating System (AGPL-3.0-or-later)
"""The Yul transcript, multiproof, DEEP and FRI parts beside their Vyper counterparts on
the pinned T1 proof: the same output, the same refusals, and both gas
figures reported."""
import os

import boa
import pytest

from evm import ROOT, deploy, gas
from t1shape import AT_LAST, HEAD, regions

SPEC = os.path.join(ROOT, "..", "spec", "t1")
POS = [int(ln.split()[1]) for ln in open(os.path.join(SPEC, "kat.txt")) if ln.startswith("position")]


def proof():
    return open(os.path.join(SPEC, "proof.bin"), "rb").read()


@pytest.fixture(scope="module")
def merkle():
    yul, size = deploy("src/T1Merkle.sol", "T1Merkle")
    return yul, size, boa.load(os.path.join(ROOT, "vyper", "t1_merkle.vy"))


def test_the_multiproofs_agree_and_cost(merkle):
    yul, size, vy = merkle
    a = yul.check(proof(), POS)
    ga = gas(yul)
    b = vy.check(proof(), POS)
    gb = vy._computation.get_gas_used()
    assert list(a) == list(b)
    print(f"\nmultiproofs: Yul {ga} gas ({size} B), Vyper {gb} gas, Vyper / Yul {gb / ga:.2f}")


@pytest.mark.parametrize("at", [HEAD + 8, 20000, 40000, 50000, -1, 10, 2710])
def test_a_flipped_byte_is_refused(merkle, at):
    bad = bytearray(proof())
    bad[at] ^= 1
    with boa.reverts():
        merkle[0].check(bytes(bad), POS)


def test_a_cut_or_long_proof_is_refused(merkle):
    for bad in (proof()[:-1], proof() + b"\x00"):
        with boa.reverts():
            merkle[0].check(bad, POS)


@pytest.fixture(scope="module")
def chain():
    """The Vyper chain's inputs to FRI on the pinned proof."""
    import json
    pr = proof()
    words = json.load(open(os.path.join(SPEC, "words.json")))["words"]
    load = lambda n: boa.load(os.path.join(ROOT, "vyper", n))  # noqa: E731
    alpha, z, gammas, betas, pos = load("t1_replay.vy").replay(pr[:HEAD], words)
    offs = load("t1_merkle.vy").check(pr, pos)
    trace, comp, _, _ = regions(pr, offs)
    rows = load("t1_rows.vy").rows(trace, comp, offs, gammas)
    es = load("t1_deep.vy").deep(pr[:HEAD], pos, z, gammas, rows)[0]
    return pr, list(offs), list(pos), list(es), list(betas)


def test_fri_agrees_and_costs(chain):
    pr, offs, pos, es, betas = chain
    yul, size = deploy("src/T1Fri.sol", "T1Fri", via_ir=False)
    assert yul.fri(pr, offs, pos, es, betas)
    ga = gas(yul)
    vy = boa.load(os.path.join(ROOT, "vyper", "t1_fri.vy"))
    last = boa.load(os.path.join(ROOT, "vyper", "t1_last.vy"))
    _, _, layers, lastr = regions(pr, offs)
    fs = vy.fri(layers, offs, pos, es, betas)
    gb = vy._computation.get_gas_used()
    assert last.last(lastr, pos, fs)
    gb += last._computation.get_gas_used()
    print(f"\nFRI: Yul {ga} gas ({size} B), Vyper {gb} gas, Vyper / Yul {gb / ga:.2f}")
    for b2 in ([betas[0] + 1] + betas[1:], betas[:4] + [(betas[4] + 1) % (2**64 - 2**32 + 1)] + betas[5:]):
        with boa.reverts():
            yul.fri(pr, offs, pos, es, b2)
    bad = bytearray(pr)
    bad[AT_LAST:AT_LAST + 8] = (2**64 - 1).to_bytes(8, "big")
    with boa.reverts():
        yul.fri(bytes(bad), offs, pos, es, betas)


def test_deep_agrees_and_costs(chain):
    pr, offs, pos, es, betas = chain
    import json
    words = json.load(open(os.path.join(SPEC, "words.json")))["words"]
    load = lambda n: boa.load(os.path.join(ROOT, "vyper", n))  # noqa: E731
    _, z, gammas, _, _ = load("t1_replay.vy").replay(pr[:HEAD], words)
    yul, size = deploy("src/T1Deep.sol", "T1Deep", via_ir=False)
    got = yul.deep(pr, offs, pos, list(z), list(gammas))
    ga = gas(yul)
    assert list(got) == es
    rows, deep = load("t1_rows.vy"), load("t1_deep.vy")
    trace, comp, _, _ = regions(pr, offs)
    r = rows.rows(trace, comp, offs, gammas)
    gb = rows._computation.get_gas_used()
    deep.deep(pr[:HEAD], pos, z, gammas, r)
    gb += deep._computation.get_gas_used()
    print(f"\nDEEP: Yul {ga} gas ({size} B), Vyper {gb} gas, Vyper / Yul {gb / ga:.2f}")
    for at in (offs[3] + 16, offs[26 + 3] + 40, 60):
        bad = bytearray(pr)
        bad[at:at + 8] = (2**64 - 1).to_bytes(8, "big")
        with boa.reverts():
            yul.deep(bytes(bad), offs, pos, list(z), list(gammas))


def test_the_transcript_agrees_and_costs():
    import json
    pr = proof()
    words = json.load(open(os.path.join(SPEC, "words.json")))["words"]
    yul, size = deploy("src/T1Replay.sol", "T1Replay", via_ir=False)
    out = list(yul.replay(pr, words))
    ga = gas(yul)
    kat = [[int(x) for x in ln.split()[1:]] for ln in open(os.path.join(SPEC, "kat.txt"))]
    assert out == [x for row in kat for x in row]
    vy = boa.load(os.path.join(ROOT, "vyper", "t1_replay.vy"))
    vy.replay(pr[:HEAD], words)
    gb = vy._computation.get_gas_used()
    print(f"\ntranscript: Yul {ga} gas ({size} B), Vyper {gb} gas, Vyper / Yul {gb / ga:.2f}")
    for at in (0, 2700, HEAD - 3):
        bad = bytearray(pr)
        bad[at] ^= 1
        with boa.reverts():
            yul.replay(bytes(bad), words)
    for i, v in ((3, 2**64 - 2**32 + 1), (44, 2**61)):
        w = list(words)
        w[i] = v
        with boa.reverts():
            yul.replay(pr, w)
