# NONOS Operating System (AGPL-3.0-or-later)
"""A model of the whole verify transaction of the T1 transfer against the
levers of the proof shape, at 100 or more summed bits, one transaction, no
outer proof. A study: it changes nothing of the pinned 0.9.4 proof.

    python3 evm/levers.py [--seeds N]

Bits: the summed error of stark_params::Report (BCIKS20 Johnson radius,
m = 64), ported here and checked against the 100.24 of spec/t1. Bytes: the
wire of format 8 (docs/06 section 6.6) with the digests of a multiproof
counted over random query positions, checked against the 52,226 bytes of
spec/t1. Execution: the parts of evm/gas_profile.py at spec/t1, each scaled
by the count it grows with (hashes, values opened, folds), plus 2,688 for
MODEXP under Osaka; a model, calibrated at one point, not a measurement.
A whole transaction is 21,000, the calldata and the execution, or the
EIP-7623 floor, whichever is more."""
import argparse
import math
import random

P = 2**64 - 2**32 + 1
FIELD = 3 * math.log2(P)
BASE = dict(rate=7, q=23, g=20, fold=3, final=6, cap=0, width=51, inv="modexp")
LOG_TRACE, CONSTRAINTS, MAX_DEGREE, M = 11, 301, 8, 64
# Execution of spec/t1 by part (evm/gas_profile.py, Prague) and what each grows with.
FRAME, MERKLE, DEEP, FRI, KECCAK_MERKLE = 81_748, 346_101, 274_343, 285_815, 51_786
# The anvil transaction of spec/t1 (docs/06): Osaka execution through the entry, and the entry.
E_T1, ENTRY, MODEXP_OSAKA = 1_404_787, 66_066, 4 * 1_008


def bits(rate, q, g, fold, log_n, final=6):
    """Report::total of stark_params, every grind g, deep_lines 2."""
    line = FIELD + math.log2(3) + 7 - 7 * math.log2(2 * M + 1) - 2 * log_n - 1.5 * rate
    log_d = log_n - rate
    folds = min(-(-(log_d - final) // fold), log_d // fold)
    rounds = [FIELD - math.log2(CONSTRAINTS), FIELD - math.log2(MAX_DEGREE * 2**LOG_TRACE),
              line + g - 1, q * (rate / 2 - math.log2(1 + 1 / (2 * M))) + g]
    err = folds * 2**-(line - math.log2(2**fold - 1) + g) + sum(2**-r for r in rounds)
    return -math.log2(err), folds


def multiproof(log_leaves, leaves, cap):
    """(digests sent, hashes computed) for the leaves opened in a binary
    tree of 2^log_leaves, its top `cap` levels sent whole as the root."""
    sent, hashes, level = 0, len(leaves), set(leaves)
    for _ in range(log_leaves - cap):
        sent += sum(1 for i in level if i ^ 1 not in level)
        level = {i >> 1 for i in level}
        hashes += len(level)
    return sent + (2**cap - 1 if cap else 0), hashes


def shape(rate, q, g, fold, final, cap, width, inv, seeds):
    log_n = LOG_TRACE + rate
    b, folds = bits(rate, q, g, fold, log_n, final)
    last = log_n - rate - fold * folds
    trees = [log_n, log_n] + [log_n - fold * (k + 1) for k in range(folds)]
    sent = hashed = 0
    rng = random.Random(1)
    for _ in range(seeds):
        pos = [rng.randrange(2**log_n) for _ in range(q)]
        for t in trees:
            s, h = multiproof(t, sorted({p % 2**t for p in pos}), cap)
            sent, hashed = sent + s, hashed + h
    sent, hashed = sent / seeds, hashed / seeds
    radix = 2**fold
    leaf_bytes = 16 + 8 * width + 232 + folds * (16 + 24 * 2**fold)
    head = 5 + 50 + 2 * 24 * width + 192 + 25 * folds + 8 * (folds + 2) + 24 * 2**last
    proof = head + q * leaf_bytes + 25 * sent
    return dict(bits=b, folds=folds, last=last, proof=proof, digests=sent, hashed=hashed, q=q, width=width, radix=radix,
                leaf=q * leaf_bytes, inv=inv)


def cost(s, b):
    """Execution and the whole transaction of shape s, from the measured
    E of spec/t1 and each part scaled from b, the shape of spec/t1."""
    merkle_rest = (MERKLE - KECCAK_MERKLE) * (s["hashed"] / b["hashed"] - 1)
    merkle_keccak = KECCAK_MERKLE * ((s["leaf"] + 25 * s["hashed"]) / (b["leaf"] + 25 * b["hashed"]) - 1)
    deep = DEEP * (s["q"] * (s["width"] + 9) / (b["q"] * (b["width"] + 9)) - 1)
    fri = FRI * (0.8 * s["q"] * s["folds"] * s["radix"] / (b["q"] * b["folds"] * b["radix"])
                 + 0.2 * s["q"] * 2**s["last"] / (b["q"] * 2**b["last"]) - 1)
    copies = (0.4 * FRAME + ENTRY) * (s["proof"] / b["proof"] - 1)
    inverse = -MODEXP_OSAKA - 4 * 100 + 300 if s["inv"] == "batched" else 0
    e = E_T1 + merkle_rest + merkle_keccak + deep + fri + copies + inverse
    proof = s["proof"]
    data = 4 + 32 + 2_560 + 32 + -(-proof // 32) * 32
    zero = 2_629 + (proof - 52_226) / 256
    intrinsic = 21_000 + 4 * zero + 16 * (data - zero)
    floor = 21_000 + 10 * zero + 40 * (data - zero)
    return e, max(intrinsic + e, floor)


def main():
    a = argparse.ArgumentParser()
    a.add_argument("--seeds", type=int, default=64)
    seeds = a.parse_args().seeds
    print("| rate | q | grind | radix | last | cap | width | inverse | bits | proof B | digests | E | total |")
    print("|---:|---:|---:|---:|---:|---:|---:|---|---:|---:|---:|---:|---:|")
    b = shape(**BASE, seeds=seeds)
    rows, seen = [], set()
    for rate in (6, 7, 8, 9):
        for g in (20, 24, 28):
            for fold in (3, 4):
                for cap in (0, 4, 6, 8):
                    for inv in ("modexp", "batched"):
                        q = next((q for q in range(8, 60) if bits(rate, q, g, fold, LOG_TRACE + rate)[0] >= 100), None)
                        if q is None or (rate, q, fold, cap, inv) in seen:
                            continue
                        seen.add((rate, q, fold, cap, inv))
                        s = shape(rate, q, g, fold, BASE["final"], cap, BASE["width"], inv, seeds)
                        rows.append(((rate, q, g, 2**fold, BASE["final"], cap, BASE["width"], inv), s, cost(s, b)))
    rows.sort(key=lambda r: r[2][1])
    head = (BASE["rate"], BASE["q"], BASE["g"], 8, BASE["final"], 0, BASE["width"], BASE["inv"])
    for k, s, (e, total) in [(head, b, cost(b, b))] + rows[:15]:
        print("| " + " | ".join(str(x) for x in k) + f" | {s['bits']:.2f} | {s['proof']:,.0f} | {s['digests']:,.0f} "
              f"| {e:,.0f} | {total:,.0f} |")
    w = shape(**{**BASE, "width": 50}, seeds=seeds)
    print(f"\none trace column fewer: {cost(b, b)[1] - cost(w, b)[1]:,.0f} gas")

if __name__ == "__main__":
    main()
