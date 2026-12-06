# NONOS Operating System (AGPL-3.0-or-later)
"""The Yul measurement parts (src/T1*.sol) beside their Vyper counterparts on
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


@pytest.mark.parametrize("at", [HEAD + 8, 20000, 40000, 55000, -1, 10, 2710])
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


def test_the_rules_agree_and_cost():
    import random
    P = 2**64 - 2**32 + 1
    rng = random.Random(3)
    yul = [deploy(f"src/T1Rules{k}.sol", f"T1Rules{k}", via_ir=False, optimize=False)[0] for k in range(1, 6)]
    vy = [boa.load(os.path.join(ROOT, "vyper", f"rules_part{k}.vy")) for k in range(1, 5)]
    for asset in ([7, 8, 9, 10, 11], [0] * 5):
        words = [rng.randrange(1 << 61) for _ in range(66)]
        words[48:53] = asset
        tz, tgz = [rng.randrange(P) for _ in range(153)], [rng.randrange(P) for _ in range(153)]
        alpha, pw = [rng.randrange(P) for _ in range(3)], [rng.randrange(P) for _ in range(3)]
        out, g = [], []
        for parts in (yul, vy):
            sets, p, total = [0] * 126, pw, 0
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
    z, tz, acc, sets, pw = ([rng.randrange(P) for _ in range(n)] for n in (3, 153, 3, 126, 3))
    assert list(yp.periodic(z)) == list(vp.periodic(z))
    print(f"\nperiodic: Yul {gas(yp)} gas, Vyper {gas(vp)} gas, Vyper / Yul {gas(vp) / gas(yp):.2f}")
    out, g = [], []
    for i1, i2, rest in (yd, vd):
        a, b = list(i1.inverses(z)), list(i2.inverses(z))
        out.append((a, b, list(rest.rest(z, tz, acc, sets, pw, a, b))))
        g.append(gas(i1) + gas(i2) + gas(rest))
    assert out[0] == out[1]
    print(f"divisors: Yul {g[0]} gas, Vyper {g[1]} gas, Vyper / Yul {g[1] / g[0]:.2f}")


YUL_PARTS = [("T1Replay", False, True), ("T1Merkle", True, True), ("T1Deep", False, True), ("T1Fri", False, True),
             ("T1Periodic", False, False), ("T1Lane0", False, False), ("T1Lane1", False, False),
             ("T1Transitions", False, False)] + [(f"T1Rules{k}", False, False) for k in range(1, 6)] + [
             ("T1Inverses1", False, False), ("T1Inverses2", False, False), ("T1Rest", False, False)]


@pytest.fixture(scope="module")
def yul_verifier():
    from evm import deploy_args
    parts = [deploy(f"src/{n}.sol", n, via_ir=ir, optimize=opt)[0].address for n, ir, opt in YUL_PARTS]
    return deploy_args("src/T1VerifierYul.sol", "T1VerifierYul", [parts])


def test_the_yul_verifier_accepts_and_costs(yul_verifier):
    import json
    from eth_abi import encode
    pr = proof()
    words = json.load(open(os.path.join(SPEC, "words.json")))["words"]
    assert yul_verifier.verify(pr, words)
    e = gas(yul_verifier)
    data = bytes(4) + encode(["bytes", "uint256[66]"], [pr, words])
    z = data.count(0)
    total = 21000 + max(4 * z + 16 * (len(data) - z) + e, 10 * z + 40 * (len(data) - z))
    print(f"\nT1 verify, Yul: E {e}, EIP-7623 total {total}")


@pytest.mark.parametrize("at", [5, 100, 2000, 2700, 2900, HEAD - 3, 20000, 45000, -1])
def test_the_yul_verifier_refuses_a_flipped_byte(yul_verifier, at):
    import json
    words = json.load(open(os.path.join(SPEC, "words.json")))["words"]
    bad = bytearray(proof())
    bad[at] ^= 1
    with boa.reverts():
        yul_verifier.verify(bytes(bad), words)
