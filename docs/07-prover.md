# 7. The prover

`stark8::stark::prove_with` over any admitted AIR. Measured on a 4-core 2.3 GHz Xeon (eight
threads oversubscribe it); `python3 evm/measure_t1.py target/release/emit_t1_transfer` reproduces
section 7.1, `target/release/t1_grind_times spec/t1/shape.txt 100` section 7.2.

## 7.1 The pinned transfer

| threads | time | peak memory |
|---:|---:|---:|
| 1 | 5.65 s | 55 MB |
| 4 | 1.79 s | 63 MB |
| 8 | 1.86 s | 74 MB |

Without its grinds (`t1_row 6 27 0 0 0 6 k25 compact transfer`) the same shape takes 3.89 s on one
thread and 1.32 s on four. The rest is the four 20-bit grinds; this statement's least query
nonce is 1,664,538.

## 7.2 Across statements

A proof's time is partly its statement's luck: each grind's least nonce is geometric with mean
2^20, about a million Keccak calls, four grinds in all. `t1_grind_times` proves the example
transfer under 100 entropies (`t1 grind 0` to `t1 grind 99`):

| threads | p50 | p90 | p99 | mean | max |
|---:|---:|---:|---:|---:|---:|
| 1 | 5.24 s | 6.28 s | 6.99 s | 5.35 s | 7.14 s |
| 4 | 1.58 s | 1.87 s | 1.96 s | 1.60 s | 2.04 s |

## 7.3 The query grind against the tail

The query grind sets the tail: a g-bit grind's 99th percentile is about 4.6 times its mean of
2^g calls. Each point below holds at least 100 summed bits with the fewest queries for its grind
(commit and DEEP grinds 20), measured over the same 100 entropies; bytes and gas are the example
statement's at grinds aside, the gas modelled from the measured point at 25 queries.

| query grind | queries | summed bits | proof bytes | Yul call gas | p99, 1 thread | p99, 4 threads |
|---:|---:|---:|---:|---:|---:|---:|
| 16 | 29 | 102.67 | 65,101 | 2,766,877 | 6.81 s | 2.02 s |
| 18 | 28 | 101.69 | 63,229 | 2,695,384 | 6.67 s | 1.92 s |
| **20** | **27** | **100.69** | **60,457** | **2,608,513** | **6.99 s** | **1.96 s** |
| 22 | 27 | 102.70 | 60,457 | 2,608,513 | 12.27 s | 3.40 s |
| 24 | 26 | 101.71 | 57,994 | 2,526,536 | 24.41 s | 6.97 s |

T1 is the cheapest point within 10 s at the 99th percentile on one core. A point's times come
from `t1_grind_times` on a copy of `spec/t1/shape.txt` with its `queries` and `query_grind`, and its
bytes from `t1_row 6 <queries> 0 0 0 6 k25 compact transfer`.

## 7.4 Parallelism

With the `std` feature (or its alias `parallel`) the prover runs on every core. The trace and
composition commitments, the quotient over the evaluation domain, DEEP over the domain and every
Merkle level are computed a coset or a block at a time on separate threads and joined in order
(`stark8::par`). A grind (`stark8::grind`) gives each thread its own run of 2^14 nonces a round,
stops at the first round with a hit and keeps that round's least, which is the nonce a sequential
search finds. So a proof's bytes do not depend on the thread count; CI re-emits `spec/t1` at one
thread and at four and compares them byte for byte. `NONOS_PROVER_THREADS` sets the count; by
default, every core.

## 7.5 The attestation

At the format 8 set, 2^9 rows, one slot of a 256-slot tree: 1.44 s and a 13 MB peak on one
thread, 112,677 bytes, verified in 1.4 ms (`target/release/bench_attest8`); most of it is the
four 20-bit grinds, so more threads add little (1.50 s on four).
