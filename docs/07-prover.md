# 7. The prover

`stark8::stark::prove_with` over any admitted AIR. Measured on a 4-core machine (eight threads
oversubscribe it); `python3 evm/measure_t1.py target/release/emit_t1_transfer` reproduces section
7.1, `target/release/t1_grind_times spec/t1/shape.txt 100` section 7.2.

## 7.1 The pinned transfer

| threads | time | peak memory |
|---:|---:|---:|
| 1 | 19.91 s | 55 MB |
| 4 | 5.30 s | 63 MB |
| 8 | 6.58 s | 75 MB |

Without its grinds (`t1_row 6 25 0 0 0 6 k25 compact transfer`) the same proof takes 1.22 s on four
threads. The rest is the grinds, and this statement's least query nonce is 39,609,938.

## 7.2 Across statements

A proof's time is its statement's luck. The query grind is 26 bits, so its least nonce is
geometric with mean 2^26, about 67M Keccak calls, beside about 3 · 2^20 for the commit and DEEP
grinds. `t1_grind_times` proves the example transfer under 100 entropies (`t1 grind 0` to
`t1 grind 99`) on four threads:

| p50 | p90 | p99 | mean | max |
|---:|---:|---:|---:|---:|
| 6.00 s | 15.11 s | 34.35 s | 8.25 s | 36.37 s |

The query nonces average 67.4M against 2^26 = 67.1M. The tail is the exponential's: nothing
bounds a single proof's time, and one proof in a hundred takes about 5.7 times the median.

## 7.3 Parallelism

With the `std` feature (or its alias `parallel`) the prover runs on every core. The trace and
composition commitments, the quotient over the evaluation domain, DEEP over the domain and every
Merkle level are computed a coset or a block at a time on separate threads and joined in order
(`stark8::par`). A grind (`stark8::grind`) gives each thread its own run of 2^14 nonces a round,
stops at the first round with a hit and keeps that round's least, which is the nonce a sequential
search finds. So a proof's bytes do not depend on the thread count; CI re-emits `spec/t1` at one
thread and at four and compares them byte for byte. `NONOS_PROVER_THREADS` sets the count; by
default, every core.

## 7.4 The attestation

At the format 8 set, 2^9 rows, one slot of a 256-slot tree: 1.44 s and a 13 MB peak on one
thread, 112,677 bytes, verified in 1.4 ms (`target/release/bench_attest8`); most of it is the
four 20-bit grinds, so more threads add little (1.50 s on four).
