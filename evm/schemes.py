# NONOS Operating System (AGPL-3.0-or-later)
"""Phase A of the sub-1M study: the whole verify transaction of a STARK of
the T1 statement under three low-degree tests, FRI, STIR and WHIR, searched
jointly over the proof shape and the statement. A model, calibrated at the
anvil transaction of spec/t1 (docs/06); it changes nothing of the 0.9.4 pin.

    python3 evm/schemes.py [--seeds N]

Soundness, every term summed (the bits of docs/03 section 3.1):
- FRI: BCIKS20 Theorem 1.6, correlated agreement up to the Johnson radius
  (the bound of the 0.9.4 proof); every layer queried at the t0 positions.
- STIR [ACFRS24]: each round folds by 2^f and halves the domain, so the rate
  of round i is rho_0 * 2^(i (1 - f)); round i needs its own queries t_i
  under the same Johnson-radius proximity gaps, plus an out-of-domain
  sample per round (error d_i * L^2 / |K|, L the Johnson list size).
- WHIR [ACFY24b]: the same rate schedule, a sumcheck of f rounds per round
  (error 2 / |K| a round), mutual correlated agreement up to the Johnson
  radius, proved for Reed-Solomon codes by Habbock 2025 (as reported by the
  SoK of ePrint 2026/1367). Its capacity regime is a conjecture: not used.
Each round is credited bits(t) = t * log2(1 / (sqrt(rho) (1 + 1/2m))) + its
grind; the first round also opens the trace and composition rows.

Execution: each operation is priced from the gas_profile parts of spec/t1:
280 a Merkle node and 1 a hashed byte, 199 an opened value through DEEP, 620
a folded value, 78 a last-layer coefficient a query, 1,060 a constraint at
z, 1.9 a calldata byte copied, 2,688 for MODEXP under Osaka. Prover time is
on the 4-vCPU AVX2 Xeon of docs/07, one thread: 2.62 s at the 2^18 domain
and 51 + 27 columns, scaled with domain and columns, plus 12.6 million
Keccak calls a second of grinding."""
import argparse
import math
import random

M = 64
DIGEST = 25
CAL = 0.93549  # the summed unit prices over E of spec/t1, 1,404,787 on anvil


def qbits(rate):
    return rate / 2 - math.log2(1 + 1 / (2 * M))


def line(ext_bits, log_n, rate):
    return ext_bits + math.log2(3) + 7 - 7 * math.log2(2 * M + 1) - 2 * log_n - 1.5 * rate


def multiproof(log_leaves, leaves, cap):
    sent, hashes, level = 0, len(leaves), set(leaves)
    for _ in range(log_leaves - cap):
        sent += sum(1 for i in level if i ^ 1 not in level)
        level = {i >> 1 for i in level}
        hashes += len(level)
    return sent + (2**cap - 1 if cap else 0), hashes


def tree(log_leaves, t, cap, rng, seeds):
    s = h = 0
    for _ in range(seeds):
        a, b = multiproof(log_leaves, {rng.randrange(2**log_leaves) for _ in range(t)}, cap)
        s, h = s + a, h + b
    return s / seeds, h / seeds


def model(scheme, st, rate, fold, g, cap, final, seeds, pack, slack=0.0):
    """st: the statement (log_rows, trace columns, base cell bytes, composition
    columns, constraints, extension bits)."""
    log_rows, width, cell, comp, cons, ext = st
    log_n, log_d = log_rows + rate, log_rows
    rng = random.Random(7)
    terms = [ext - math.log2(cons), ext - math.log2(8 * 2**log_rows),
             line(ext, log_n, rate) + 20 - 1]
    need = 100 + slack
    t0 = next(t for t in range(1, 200) if t * qbits(rate) + g >= need)
    bytes_, nodes, hashed, folded, muls, opened = 0, 0, 0, 0, 0, t0 * (width + comp)
    leaf_tc = 32 + cell * width + 24 * comp
    for _ in range(2):
        s, h = tree(log_n, t0, cap, rng, seeds)
        bytes_, nodes = bytes_ + DIGEST * s + DIGEST, nodes + h
    bytes_ += t0 * leaf_tc
    hashed += t0 * leaf_tc
    terms.append(t0 * qbits(rate) + g)
    rounds, r, ln, ld, t_prev = 0, rate, log_n, log_d, t0
    while ld - fold >= final:
        rounds += 1
        leaf = 16 + 24 * 2**fold
        lt = ln - fold
        s, h = tree(lt, t_prev, cap, rng, seeds)
        bytes_ += DIGEST + DIGEST * s + t_prev * leaf
        nodes, hashed, folded = nodes + h, hashed + t_prev * leaf, folded + t_prev * 2**fold
        terms.append(line(ext, ln, r) - math.log2(2**fold - 1) + 20)
        ld -= fold
        if scheme == "fri":
            ln -= fold
            continue
        ln -= 1
        r = ln - ld
        t_prev = next(t for t in range(1, 200) if t * qbits(r) + 20 >= need)
        terms.append(t_prev * qbits(r) + 20)
        bytes_ += 24 + 8
        terms.append(ext - ld - 2 * math.log2(M / 2**-r) - 1)
        if scheme == "whir":
            bytes_ += fold * 3 * 24
            terms.append(ext - 1 - math.log2(fold))
        muls += t_prev * (t_prev + 2)
    last = 2**ld
    # values at z and gz, the composition at z, the header
    bytes_ += 24 * last + 8 * (rounds + 2) + 2 * 24 * width + 192 + 5
    total_err = sum(2**-x for x in terms)
    bits = -math.log2(total_err)
    if bits < 100 and slack < 4:
        return model(scheme, st, rate, fold, g, cap, final, seeds, pack, slack + 0.25)
    words = 80 * (8 if pack else 32)
    data = 4 + 32 + words + 32 + -(-int(bytes_) // 32) * 32
    zero = (80 * 7 + 70 if pack else 2_287 + 70) + bytes_ / 256
    e = (49_000 + 1.9 * data + 29_000 + 1_060 * cons + 280 * nodes + 1.0 * (hashed + DIGEST * nodes)
         + 199 * opened + 620 * folded + 100 * muls + 78 * t_prev * last + 4 * 1_008 + 66_066) * CAL
    intrinsic = 21_000 + 4 * zero + 16 * (data - zero)
    floor = 21_000 + 10 * zero + 40 * (data - zero)
    cols = width + comp
    prover = 2.62 * 2**(log_n - 18) * cols / 78 + (2**g + (rounds + 1) * 2**20) / 12.6e6
    return dict(bits=bits, t0=t0, rounds=rounds, proof=bytes_, e=e, total=max(intrinsic + e, floor),
                floor=floor, prover=prover)


T1 = (11, 51, 8, 9, 301, 192)


def main():
    a = argparse.ArgumentParser()
    a.add_argument("--seeds", type=int, default=16)
    a.add_argument("--prover", type=float, default=10.0, help="one-thread prover seconds at most")
    a.add_argument("--capacity", action="store_true", help="also the capacity regime, not proven")
    a.add_argument("--statements", action="store_true", help="the statement study of docs/06 section 6.9")
    args = a.parse_args()
    seeds, global_limit = args.seeds, args.prover
    globals()["LIMIT"] = global_limit
    if args.statements:
        return statement_study(seeds)
    base = model("fri", T1, 7, 3, 20, 0, 5, seeds, False)
    print(f"calibration, spec/t1 shape: bits {base['bits']:.2f}, proof {base['proof']:,.0f} B, "
          f"total {base['total']:,.0f} (anvil 2,272,383), prover {base['prover']:.2f} s (2.95 s measured)")
    statements = {"T1 (51 cols, Goldilocks^3)": T1, "T1, words packed": T1,
                  "32 cols, Goldilocks^3": (11, 32, 8, 9, 301, 192),
                  "51 cols, 31-bit^6": (12, 51, 4, 9, 301, 186), "24 cols, 31-bit^6": (12, 24, 4, 6, 200, 186),
                  "16 cols, 100 constraints, 31-bit^6, packed": (10, 16, 4, 4, 100, 186)}
    print("| statement | scheme | rate | radix | grind | cap | bits | t0 | rounds | proof B | E | total | floor | prover s |")
    print("|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|")
    for name, st in statements.items():
        pack = "packed" in name
        for scheme in ("fri", "stir", "whir"):
            best = None
            for rate in range(6, 13):
                for fold in (2, 3, 4):
                    for g in (20, 24, 28):
                        for cap in (0, 4):
                            if st[0] + rate > 24:
                                continue
                            m = model(scheme, st, rate, fold, g, cap, 3, seeds, pack)
                            if m["bits"] >= 100 and m["prover"] <= LIMIT and (best is None or m["total"] < best[1]["total"]):
                                best = ((rate, 2**fold, g, cap), m)
            (rate, radix, g, cap), m = best
            print(f"| {name} | {scheme} | 2^-{rate} | {radix} | {g} | {cap} | {m['bits']:.1f} | {m['t0']} | {m['rounds']} "
                  f"| {m['proof']:,.0f} | {m['e']:,.0f} | {m['total']:,.0f} | {m['floor']:,.0f} | {m['prover']:.1f} |")
    if args.capacity:
        print("\nThe capacity regime, a conjecture disproved in part (ePrint 2025/2046, 2026/782), for scale only:")
        globals()["qbits"] = lambda rate: rate
        for scheme in ("fri", "stir", "whir"):
            m = min((model(scheme, T1, r, f, g, 0, 3, seeds, False) for r in range(6, 13) for f in (2, 3, 4)
                     for g in (20, 24, 28)), key=lambda m: m["total"] if m["prover"] <= LIMIT else 1e12)
            print(f"T1 {scheme}: t0 {m['t0']}, proof {m['proof']:,.0f} B, total {m['total']:,.0f}")



def statement_study(seeds):
    """FRI at rate 2^-7, 20-bit grinds, the public words packed, for slimmer
    layouts of the T1 statement: the total and the prover against T1."""
    base = model("fri", T1, 7, 3, 20, 0, 5, seeds, False)
    rows = {"words packed": T1, "and the public ranges in the contract": (11, 51, 8, 9, 293, 192),
            "and 13 registers, not 19": (11, 45, 8, 9, 293, 192), "and 9 registers": (11, 41, 8, 9, 293, 192),
            "one lane, 2^12 rows, 36 columns": (12, 36, 8, 9, 170, 192),
            "one lane, 2^12 rows, 30 columns": (12, 30, 8, 9, 170, 192)}
    print("| statement | proof B | E | total | against T1 | prover, one thread |")
    for name, st in rows.items():
        m = model("fri", st, 7, 3, 20, 0, 5, seeds, True)
        print(f"| {name} | {m['proof']:,.0f} | {m['e']:,.0f} | {m['total']:,.0f} | {m['total'] - base['total']:+,.0f} "
              f"| {m['prover']:.2f} s ({base['prover']:.2f} s) |")

if __name__ == "__main__":
    main()
