# NONOS Operating System (AGPL-3.0-or-later)
"""Every T1 verifier figure, from the pinned proof (spec/t1), on titanoboa's
local EVM: each Vyper part's execution gas and the Yul part beside it where
one exists, the whole Vyper verifier's E, the call's calldata and the
EIP-7623 total, and the prover's time and peak memory.

    python3 evm/measure_t1.py [<t1_row binary>]

Prints a Markdown table. Given t1lab's emit_t1_transfer binary (cargo build
--release -p t1lab --bin emit_t1_transfer), it also proves spec/t1's
statement at 1, 4 and 8 threads (NONOS_PROVER_THREADS) and reports each
wall time and peak memory; the prover uses every thread it is given
(stark8::grind, stark8::par), the proof's bytes the same at each. Nothing leaves the machine: no network, no chain."""
import json
import os
import subprocess
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "tests"))
import boa  # noqa: E402
from eth_abi import encode  # noqa: E402
from eth_utils import keccak  # noqa: E402
from evm import RULES, deploy, gas  # noqa: E402
from t1shape import FOLDS, HEAD, LAST, Q, SETS, TREES, WORDS, regions  # noqa: E402

ROOT = os.path.dirname(os.path.abspath(__file__))
SPEC = os.path.join(ROOT, "..", "spec", "t1")
PARTS = ["t1_replay", "t1_merkle", "t1_rows", "t1_deep", "t1_fri", "t1_last", "periodic_at", "p2_lane0",
         "p2_lane1", "transitions", "rules_part1", "rules_part2", "rules_part3", "rules_part4",
         "divisors_inv1", "divisors_inv2", "divisors"]


# Each Yul part: its contract, whether by the IR pipeline, whether optimized.
YUL = ([("T1Replay", False, True), ("T1Merkle", True, True), ("T1Deep", False, True), ("T1Fri", False, True),
        ("T1Periodic", False, False), ("T1Lane0", False, False), ("T1Lane1", False, False),
        ("T1Transitions", False, False)] + [(f"T1Rules{k}", False, False) for k in range(1, RULES + 1)]
       + [("T1Inverses1", False, False), ("T1Inverses2", False, False), ("T1Rest", False, False)])


def v(name):
    return boa.load(os.path.join(ROOT, "vyper", name + ".vy"))


def prover(binary, threads):
    """Wall time and peak memory proving spec/t1's statement, the prover
    alone in its own child; the proof must be spec/t1's."""
    out = os.path.join(os.path.dirname(binary), f"t1-{threads}")
    code = ("import os, resource, subprocess, sys, time; t = time.time(); "
            "subprocess.run(sys.argv[1:], check=True, stdout=subprocess.DEVNULL, "
            f"env={{**os.environ, 'NONOS_PROVER_THREADS': '{threads}'}}); "
            "print(f'{time.time() - t:.2f} s, peak {resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss / 1024:.0f} MB')")
    r = subprocess.run([sys.executable, "-c", code, binary, out], capture_output=True, text=True, check=True)
    same = open(os.path.join(out, "proof.bin"), "rb").read() == open(os.path.join(SPEC, "proof.bin"), "rb").read()
    return r.stdout.strip() + ("" if same else " (a different proof!)")


def main():
    proof = open(os.path.join(SPEC, "proof.bin"), "rb").read()
    words = json.load(open(os.path.join(SPEC, "words.json")))["words"]
    rows = []
    alpha, z, gammas, betas, pos = (c := v("t1_replay")).replay(proof[:HEAD], words)
    y, _ = deploy("src/T1Replay.sol", "T1Replay", via_ir=False)
    y.replay(proof, words)
    rows.append(("transcript", gas(c), gas(y)))
    offs = (c := v("t1_merkle")).check(proof, pos)
    y, _ = deploy("src/T1Merkle.sol", "T1Merkle")
    y.check(proof, pos)
    rows.append((f"multiproofs, {TREES} trees", gas(c), gas(y)))
    trace, comp_r, layers, last_r = regions(proof, offs)
    r = (c := v("t1_rows")).rows(trace, comp_r, offs, gammas)
    d = gas(c)
    es, tz, tgz = (c := v("t1_deep")).deep(proof[:HEAD], pos, z, gammas, r)
    y, _ = deploy("src/T1Deep.sol", "T1Deep", via_ir=False)
    assert list(y.deep(proof, list(offs), list(pos), list(z), list(gammas))) == list(es)
    rows.append(("DEEP: row sums and values", d + gas(c), gas(y)))
    fs = (c := v("t1_fri")).fri(layers, offs, pos, es, betas)
    f = gas(c)
    assert (c := v("t1_last")).last(last_r, pos, fs)
    y, _ = deploy("src/T1Fri.sol", "T1Fri", via_ir=False)
    y.fri(proof, list(offs), list(pos), list(es), list(betas))
    rows.append((f"FRI, {FOLDS * Q} folds and the last layer ({LAST} coefficients)", f + gas(c), gas(y)))
    comp = 0
    per = (c := v("periodic_at")).periodic(z)
    comp += gas(c)
    lanes = []
    for n in ("p2_lane0", "p2_lane1"):
        lanes.append((c := v(n)).lane(tz, tgz, per))
        comp += gas(c)
    acc, pw = (c := v("transitions")).transitions(lanes[0], lanes[1], per, tz, tgz, alpha)
    comp += gas(c)
    sets = [0] * (3 * SETS)
    for k in range(1, 5):
        sets, pw = (c := v(f"rules_part{k}")).part(tz, tgz, words, alpha, pw, sets)
        comp += gas(c)
    inv = []
    for h in (1, 2):
        inv.append((c := v(f"divisors_inv{h}")).inverses(z))
        comp += gas(c)
    (c := v("divisors")).rest(z, tz, acc, sets, pw, inv[0], inv[1])
    comp += gas(c)
    ycomp = 0
    y = {n: deploy(f"src/{n}.sol", n, via_ir=False, optimize=False)[0] for n, _, _ in YUL[4:]}
    per = y["T1Periodic"].periodic(z)
    ycomp += gas(y["T1Periodic"])
    ls = [y[f"T1Lane{i}"].lane(tz, tgz, per) for i in (0, 1)]
    ycomp += gas(y["T1Lane0"]) + gas(y["T1Lane1"])
    acc, pw = y["T1Transitions"].transitions(ls[0], ls[1], per, tz, tgz, alpha)
    ycomp += gas(y["T1Transitions"])
    sets = [0] * (3 * SETS)
    for k in range(1, RULES + 1):
        sets, pw = y[f"T1Rules{k}"].part(tz, tgz, words, alpha, pw, sets)
        ycomp += gas(y[f"T1Rules{k}"])
    inv = [y[f"T1Inverses{h}"].inverses(z) for h in (1, 2)]
    ycomp += gas(y["T1Inverses1"]) + gas(y["T1Inverses2"])
    y["T1Rest"].rest(z, tz, acc, sets, pw, inv[0], inv[1])
    rows.append(("composition at z", comp, ycomp + gas(y["T1Rest"])))
    ver = boa.load(os.path.join(ROOT, "vyper", "t1_verifier.vy"), [v(n).address for n in PARTS])
    # As a transaction starts: every account cold (EIP-2929). titanoboa keeps
    # what deploying touched warm, which took 2,500 gas off each part called.
    boa.env.evm.reset_access_counters()
    assert ver.verify(proof, words)
    e = gas(ver)
    sel = keccak(f"verify(bytes,uint256[{WORDS}])".encode())[:4]
    data = sel + encode(["bytes", f"uint256[{WORDS}]"], [proof, words])
    zero = data.count(0)
    total = 21000 + max(4 * zero + 16 * (len(data) - zero) + e, 10 * zero + 40 * (len(data) - zero))
    print("| part | Vyper gas | Yul gas | Vyper / Yul |\n|---|---:|---:|---:|")
    for name, a, b in rows:
        print(f"| {name} | {a:,} | {f'{b:,}' if b else ''} | {f'{a / b:.2f}' if b else ''} |")
    from evm import deploy_args
    from evm import yul_parts
    yv = deploy_args("src/T1VerifierYul.sol", "T1VerifierYul", [[p.address for p in yul_parts()]])
    boa.env.evm.reset_access_counters()
    assert yv.verify(proof, words)
    ey = gas(yv)
    floor = 10 * zero + 40 * (len(data) - zero)
    ty = 21000 + max(4 * zero + 16 * (len(data) - zero) + ey, floor)
    print(f"| calls between parts, the proof's copy | {e - sum(a for _, a, _ in rows):,} | "
          f"{ey - sum(b for _, _, b in rows):,} | |")
    print(f"| **E, one verify call** | **{e:,}** | **{ey:,}** | **{e / ey:.2f}** |")
    print(f"\nproof {len(proof):,} B; calldata {len(data):,} B ({zero:,} zero); "
          f"EIP-7623 total {total:,} gas (Vyper), {ty:,} gas (Yul)")
    if len(sys.argv) > 1:
        for n in (1, 4, 8):
            print(f"prover, {n} threads on {os.cpu_count()} cores: {prover(sys.argv[1], n)}")


if __name__ == "__main__":
    main()
