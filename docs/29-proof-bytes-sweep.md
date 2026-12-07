# 29. The proof-bytes sweep

Status: adopted. `python3 t1lab/sweep.py target/release` regenerates the grid; the recommended
set, measured end to end on regenerated verifiers (section 4), is now the T1 set (`spec/t1`).

## 1. Method

For each rate 2^-3 to 2^-6, query grind 20, 24, 26, 28 and 32, final degree 2^3 and 2^6, and
25- or 32-byte digests, `t1_plan` takes the fewest queries that give 100 summed bits (Johnson
radius, BCIKS20, the soundness calculator); commit and DEEP grinds stay at 20. `t1_row` proves
the transfer at that set on four threads, compact wire. Per point:

- **bytes**: the proof. A proof's bytes do not depend on its grinds, so it is proved with grinds
  of 0; the bits are the planner's at the real grinds.
- **floor**: the verify call's EIP-7623 floor, 21,000 + 10z + 40n over the whole calldata.
- **E**: the Yul verifier's execution gas, modelled from the T1 verifier's measured per-unit
  costs (docs/28): a multiproof Keccak call, a query's DEEP value, a query's fold, a last-layer
  coefficient, the frame's copy of a byte. At the T1 set the model gives 1,559,585 against the
  measured 1,557,105 (+0.16%).
- **total**: 21,000 + max(4z + 16n + E, 10z + 40n).
- **prover**: the proof without grinds, measured on four threads, plus the grinds' expected
  Keccak calls (2^gq + 3 2^20) at 10.56 million a second (four cores, docs/25); a grind's time is
  that statement's luck, exponential about this mean.

## 2. Results

25-byte digests, the lowest totals first; the full grid of 80 points is the script's output.

| rate | grind | final | q | bits | bytes | floor | E | total | prover s | MB |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 2^-6 | 32 | 2^6 | 23 | 100.74 | 52,969 | 2,163,170 | 1,438,634 | 2,316,502 | 408.2 | 63 |
| 2^-6 | 32 | 2^3 | 23 | 100.74 | 57,951 | 2,359,710 | 1,495,421 | 2,451,905 | 408.2 | 64 |
| **2^-6** | **26** | **2^6** | **25** | **100.72** | **56,788** | **2,315,580** | **1,519,055** | **2,457,887** | **7.8** | **64** |
| 2^-6 | 28 | 2^6 | 25 | 102.72 | 56,788 | 2,315,580 | 1,519,055 | 2,457,887 | 26.9 | 63 |
| 2^-6 (T1) | 24 | 2^6 | 26 | 101.71 | 58,910 | 2,398,410 | 1,559,915 | 2,531,879 | 3.1 | 64 |
| 2^-5 | 32 | 2^6 | 28 | 101.69 | 59,954 | 2,440,740 | 1,602,141 | 2,591,037 | 407.8 | 42 |
| 2^-6 | 20 | 2^6 | 27 | 100.70 | 61,232 | 2,491,670 | 1,600,746 | 2,610,014 | 1.6 | 64 |
| 2^-5 | 28 | 2^6 | 29 | 100.17 | 61,801 | 2,515,430 | 1,640,687 | 2,659,459 | 26.5 | 41 |
| 2^-5 | 26 | 2^6 | 30 | 100.66 | 63,023 | 2,563,650 | 1,679,235 | 2,717,295 | 7.4 | 42 |
| 2^-5 | 24 | 2^6 | 31 | 101.15 | 64,495 | 2,622,230 | 1,717,708 | 2,779,200 | 2.6 | 42 |
| 2^-4 | 32 | 2^6 | 35 | 101.61 | 69,292 | 2,814,470 | 1,824,838 | 2,963,226 | 407.5 | 31 |
| 2^-4 | 28 | 2^6 | 37 | 101.58 | 71,244 | 2,891,980 | 1,897,326 | 3,066,718 | 26.3 | 30 |
| 2^-4 | 26 | 2^6 | 38 | 101.57 | 73,658 | 2,987,440 | 1,935,129 | 3,142,705 | 7.2 | 30 |
| 2^-3 | 32 | 2^6 | 46 | 100.48 | 82,076 | 3,323,330 | 2,166,135 | 3,508,067 | 407.5 | 25 |
| 2^-3 | 28 | 2^6 | 49 | 100.95 | 87,325 | 3,533,520 | 2,271,441 | 3,697,449 | 26.2 | 25 |
| 2^-3 | 26 | 2^6 | 50 | 100.44 | 88,697 | 3,586,970 | 2,306,486 | 3,753,874 | 7.1 | 25 |

What moves the total:

- **Rate.** Each halving of the rate (2^-3 to 2^-6) takes 4 to 13 queries off and the total
  falls by 0.20 to 0.70 million; the prover's memory grows from 25 to 64 MB. 2^-6 is best at
  every grind.
- **Query grind.** Four more bits buy one to three queries; 32 bits gives the lowest totals
  but an expected 408 s, far past 30.
- **Final degree.** 2^6 beats 2^3 at every point: one fold fewer removes a tree and its
  multiproof, about 6,600 bytes, for 56 more last-layer coefficients.
- **Digest width.** 32-byte digests add 5,807 to 11,281 bytes and 96,831 to 393,430 gas to
  every point; 25 bytes (a 2^100 collision search, docs/22) is the width.
- **Merkle caps.** A cap of height h sends 2^h - 1 more digests a tree to spare the top h
  levels' siblings, but the multiproof already shares those levels: at 25 queries a cap saves
  0, 0, 1.1, 11.5, 44.0 and 101.0 digests at h = 1 to 6 and costs 4, 12, 28, 60, 124 and 252.
  No cap height pays.
- **Fold factor.** Format 8 folds at radix 8 and the calculator bounds radix 8; another factor
  is a format change whose bits nothing here proves, so it is not in the grid.

## 3. Recommendation

**Rate 2^-6, 25 queries, a 26-bit query grind, 20-bit commit and DEEP grinds, final degree 2^6,
25-byte digests**: 100.72 summed bits, the lowest total whose prover stays within 30 s. It
draws one query fewer than T1 for two more grind bits.

- Lean decides its bits with no axioms: `Shield.T1.t1_clears_one_hundred` and `t1_summed_bits`
  (between 2^-100.8 and 2^-100.7), with DEEP's two lines; the set before it is kept as
  `pre_sweep_summed_bits` (101.7 to 101.8).
- Its prover's grinds expect 2^26 + 3 2^20 Keccak calls, 6.7 s on four cores; the 99th
  percentile of a 26-bit grind is 4.6 times its mean, about 32 s with the rest of the proof.
  Measured over 100 statements on four threads (docs/25): median 6.51 s, 99th percentile
  31.94 s, mean 8.24 s; the pinned statement proves in 2.41 s.
- The 28-bit grind gives the same proof shape at 102.72 bits for an expected 26.9 s, its 90th
  percentile about a minute.

## 4. The recommended set, measured

The verifiers regenerated for it from spec/t1 (every count follows `spec/t1/shape.txt`);
72/72 EVM tests pass and `ref/t1.py` accepts the proof and refuses tampering.

| | before the sweep | T1 now | change |
|---|---:|---:|---:|
| proof bytes | 58,410 | 56,613 | -1,797 |
| floor | 2,379,930 | 2,308,610 | -71,320 |
| Yul E | 1,557,105 | 1,518,045 | -39,060 |
| Yul call | 2,521,677 | 2,454,089 | -67,588 |
| Vyper E | 3,074,699 | 3,002,204 | -72,495 |
| Vyper call | 4,039,271 | 3,938,248 | -101,023 |

Adopting it was a pin: spec/t1 re-emitted at the set and the generated verifiers with it. It
changed no verifier logic: the set is one file's values.

## 5. Reproduce

    cargo build --release -p t1lab --bin t1_row --bin t1_plan
    python3 t1lab/sweep.py target/release --json sweep.json
    cd lean && lake build Shield.T1
