#!/usr/bin/env python3
# NONOS Operating System (AGPL-3.0-or-later)
"""Differential fuzz of the T1 verifiers on mutated proofs: the pinned T1
proof (spec/t1) and the user proof (spec/t1-user), each mutated COUNT times,
each mutant judged by the Rust verifier (t1_verify_dir) and by the on-chain
verifier, the chain entry vyper/t1_entry.vy in front of the Yul verifier,
under titanoboa. Classes, in turn: one bit flipped, 2 to 16 bits flipped,
truncated, extended, two opened leaves of one tree swapped, two multiproof
digests of one tree swapped, a public word changed, a public word written
as itself plus p; and once each, the replays at another margin
(t1lab emit_margins). The two valid proofs go in every batch. Exit 0 only
when both verifiers refuse every mutant, accept both valid proofs, and
agree on every case; every other case is printed and written to --findings.
With --wasm the nox_verify_wasm module judges too (verify_dir.mjs under
node), and with --vyper the Vyper verifier; every judge must refuse every
mutant and accept the valid proofs.
Each worker runs under an address space cap (--mem, 2 GiB by default), is
replaced after --recycle batches so titanoboa state cannot grow without
bound, and reports its peak resident memory per batch. The gas of every
accepted case is recorded, and each one above the gas of the pinned T1
proof is listed apart (ABOVE PINNED GAS): a cost to budget for, not a
disagreement of the verifiers.

    python3 ci/verifier_fuzz.py RUST_BIN MARGINS_DIR --count 50000 --jobs 4

Batches are made from (seed, batch index) alone, so a run is repeatable and
each batch can be run again on its own (--only)."""
import argparse
import json
import multiprocessing as mp
import os
import random
import resource
import subprocess
import sys
import tempfile
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path[:0] = [HERE, os.path.join(ROOT, "ref"), os.path.join(ROOT, "evm", "tests")]
from cross_verify import P, verdicts, write  # noqa: E402

CLASSES = ["flip1", "flipk", "truncate", "extend", "swap_leaf", "swap_digest", "word", "word_plus_p"]


def load(name):
    d = os.path.join(ROOT, "spec", name)
    words = json.load(open(os.path.join(d, "words.json")))["words"]
    return open(os.path.join(d, "proof.bin"), "rb").read(), words


def spans(proof, words):
    """Byte spans of each opened leaf and each multiproof digest, per tree."""
    import compact
    import t1
    from transfer_air import TransferAir
    from verify8 import params
    from wire import Reader
    p, s = {**params(), **t1.T1}, t1.shape()
    r, dig = Reader(proof), p["digest_bytes"]
    pr = compact.head(r, s, dig)
    pos = compact.positions(TransferAir(words), p, pr, s)
    ln, out = s["log_l"], []
    depths = [ln, ln] + [ln - 3 * (l + 1) for l in range(s["folds"])]
    widths = [s["width"], 3 * s["chunks"] + 3] + [24] * s["folds"]
    for depth, width in zip(depths, widths):
        idx = sorted({q & ((1 << depth) - 1) for q in pos})
        leaves = []
        for _ in idx:
            a = r.at
            r.fps(2), r.fps(width)
            leaves.append((a, r.at))
        digs = []
        for _ in range(compact.multiproof_len(idx, depth)):
            a = r.at
            r.take(dig)
            digs.append((a, r.at))
        out.append((leaves, digs))
    assert r.at == len(proof)
    return out


def swap(b, sp, rng):
    (a0, a1), (b0, b1) = rng.sample(sp, 2)
    if a0 > b0:
        (a0, a1), (b0, b1) = (b0, b1), (a0, a1)
    return b[:a0] + b[b0:b1] + b[a1:b0] + b[a0:a1] + b[b1:]


def mutate(cls, proof, words, sp, rng):
    b, w = bytearray(proof), list(words)
    if cls in ("flip1", "flipk"):
        for _ in range(1 if cls == "flip1" else rng.randint(2, 16)):
            i = rng.randrange(8 * len(b))
            b[i // 8] ^= 1 << (i % 8)
    elif cls == "truncate":
        b = b[:rng.randrange(len(b))]
    elif cls == "extend":
        b += bytes(rng.randrange(256) for _ in range(rng.randint(1, 64)))
    elif cls in ("swap_leaf", "swap_digest"):
        k = 0 if cls == "swap_leaf" else 1
        trees = [t[k] for t in sp if len(t[k]) >= 2]
        b = bytearray(swap(bytes(b), rng.choice(trees), rng))
    elif cls == "word":
        j = rng.randrange(len(w))
        w[j] = (w[j] + rng.randrange(1, P)) % P
    else:
        small = [j for j, x in enumerate(w) if x < 2**64 - P]
        j = rng.choice(small)
        w[j] += P
    return bytes(b), w


def batch(i, a):
    """(name, class, proof, words) of batch i."""
    rng, out = random.Random(f"{a.seed}/{i}"), []
    for base, (proof, words, sp) in BASES.items():
        out.append((f"{i:05d}_{base}_valid", "valid", proof, words))
        for k in range(a.batch // 2):
            cls = CLASSES[(i * a.batch + k) % len(CLASSES)]
            mp_, mw = mutate(cls, proof, words, sp, rng)
            out.append((f"{i:05d}_{base}_{k:04d}_{cls}", cls, mp_, mw))
    if i == 0:
        for n in sorted(os.listdir(a.margins)):
            d = os.path.join(a.margins, n)
            out.append((f"00000_{n}_margin", "margin", open(os.path.join(d, "proof.bin"), "rb").read(),
                        json.load(open(os.path.join(d, "words.json")))["words"]))
    return out


def init(a):
    global BASES, ENTRY
    # The soft limit only: node, which reserves wide address space for
    # wasm, lifts it again in its own process and exits after each batch.
    resource.setrlimit(resource.RLIMIT_AS, (a.mem, resource.RLIM_INFINITY))
    BASES = {}
    for base, spec in (("t1", "t1"), ("user", "t1-user")):
        proof, words = load(spec)
        BASES[base] = (proof, words, spans(proof, words))
    import boa
    from evm import deploy_args, yul_parts
    parts = [p.address for p in yul_parts()]
    yul = deploy_args("src/T1VerifierYul.sol", "T1VerifierYul", [parts])
    ENTRY = boa.load(os.path.join(ROOT, "evm", "vyper", "t1_entry.vy"), yul.address, parts)
    global VYPER
    VYPER = None
    if a.vyper:
        from test_t1_verifier import PARTS
        vy = os.path.join(ROOT, "evm", "vyper")
        VYPER = boa.load(os.path.join(vy, "t1_verifier.vy"), [boa.load(os.path.join(vy, f"{n}.vy")).address for n in PARTS])


def node_verdicts(wasm, d):
    def lift():
        resource.setrlimit(resource.RLIMIT_AS, (resource.RLIM_INFINITY, resource.RLIM_INFINITY))
    js = os.path.join(ROOT, "nox_verify_wasm", "js", "verify_dir.mjs")
    out = subprocess.run(["node", js, wasm, d], check=True, capture_output=True, text=True, preexec_fn=lift).stdout
    return dict(line.split() for line in out.splitlines() if line.strip())


def run(job):
    i, a = job
    cases = batch(i, a)
    with tempfile.TemporaryDirectory(dir=a.tmp) as d:
        write(d, [(n, pr, w) for n, _, pr, w in cases])
        rust = verdicts([a.rust, d])
        wasm = node_verdicts(a.wasm, d) if a.wasm else {}
    rows = []
    for name, cls, proof, words in cases:
        try:
            ok, gas = bool(ENTRY.verify(proof, words)), ENTRY._computation.get_gas_used()
        except Exception:
            ok, gas = False, None
        other = {}
        if a.wasm:
            other["wasm"] = wasm.get(name, "missing")
        if VYPER is not None:
            try:
                other["vyper"] = "accept" if VYPER.verify(proof, words) else "refuse"
            except Exception:
                other["vyper"] = "refuse"
        rows.append((name, cls, rust.get(name, "missing"), "accept" if ok else "refuse", proof, words, gas, other))
    peak = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // 1024
    return i, rows, os.getpid(), peak


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("rust")
    ap.add_argument("margins")
    ap.add_argument("--count", type=int, default=1000, help="mutants per base proof")
    ap.add_argument("--batch", type=int, default=500)
    ap.add_argument("--seed", default="1")
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--only", type=int, default=None)
    ap.add_argument("--wasm", default=None, help="the nox_verify_wasm module, a third judge")
    ap.add_argument("--vyper", action="store_true", help="the Vyper verifier, one more judge")
    ap.add_argument("--mem", type=int, default=2 << 30, help="address space cap of a worker, bytes")
    ap.add_argument("--recycle", type=int, default=10, help="batches before a worker is replaced")
    ap.add_argument("--tmp", default=None)
    ap.add_argument("--findings", default="verifier-fuzz-findings")
    a = ap.parse_args()
    n = -(-2 * a.count // a.batch)
    jobs = [(i, a) for i in ([a.only] if a.only is not None else range(n))]
    tally, bad, gas, above, peaks = Counter(), 0, Counter(), Counter(), []
    pinned = None
    ctx = mp.get_context("fork")
    with ctx.Pool(a.jobs, initializer=init, initargs=(a,), maxtasksperchild=a.recycle) as pool:
        for i, rows, pid, peak in pool.imap_unordered(run, jobs):
            peaks.append(peak)
            for name, cls, rv, ev, proof, words, g, other in rows:
                want = "accept" if cls == "valid" else "refuse"
                tally[(cls, rv, ev) + tuple(f"{k} {v}" for k, v in sorted(other.items()))] += 1
                if ev == "accept":
                    gas[(name.split("_", 1)[1], g)] += 1
                    if name.endswith("_t1_valid"):
                        pinned = g
                if ev == "accept" and pinned is not None and g > pinned:
                    above[(name.split("_", 1)[1], g)] += 1
                if rv != want or ev != want or any(v != want for v in other.values()):
                    bad += 1
                    os.makedirs(a.findings, exist_ok=True)
                    write(a.findings, [(name, proof, words)])
                    print(f"FINDING {name}: want {want}, rust {rv}, chain {ev}, {other}, gas {g}", flush=True)
            print(f"batch {i} done, worker {pid} peak {peak} MiB", file=sys.stderr, flush=True)
    for (cls, rv, ev, *rest), k in sorted(tally.items()):
        print(f"{cls:12s} rust {rv:7s} chain {ev:7s} {' '.join(rest)} {k}")
    for (name, g), k in sorted(gas.items()):
        print(f"accepted {name}: gas {g}, {k} times")
    for (name, g), k in sorted(above.items()):
        print(f"ABOVE PINNED GAS {name}: {g}, {g - pinned} over, {k} times")
    print(f"pinned t1 verify gas {pinned}; worker peak resident memory {max(peaks)} MiB")
    total = sum(tally.values())
    print(f"seed {a.seed}: {total} cases, " + ("all agree, every mutant refused" if not bad else f"{bad} findings"))
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
