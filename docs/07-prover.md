# 7. The prover

`stark8::stark::prove_with` over any admitted AIR. Measured on a 4-core 2.1 GHz Xeon with AVX-512
(eight threads oversubscribe it); `python3 evm/measure_t1.py target/release/emit_t1_transfer`
reproduces section 7.1, `target/release/t1_grind_times spec/t1/shape.txt 100` section 7.2.

## 7.1 The pinned transfer

| threads | time | peak memory |
|---:|---:|---:|
| 1 | 2.18 s | 209 MB |
| 4 | 0.85 s | 213 MB |
| 8 | 0.91 s | 219 MB |

Without its grinds (`t1_row 6 27 0 0 0 6 k25 compact transfer`) the same shape takes 1.49 s on one
thread and 0.68 s on four. The rest is the four 20-bit grinds. Most of the memory is the trace's
and the composition's extensions on L, kept for every stage (section 7.4).

## 7.2 Across statements

A proof's time is partly its statement's luck: each grind's least nonce is geometric with mean
2^20, about a million Keccak calls, four grinds in all. `t1_grind_times` proves the example
transfer under 100 entropies (`t1 grind 0` to `t1 grind 99`):

| threads | p50 | p90 | p99 | mean | max |
|---:|---:|---:|---:|---:|---:|
| 1 | 1.83 s | 2.18 s | 2.62 s | 1.89 s | 2.76 s |
| 4 | 0.71 s | 0.81 s | 0.99 s | 0.71 s | 1.05 s |

## 7.3 The query grind against the tail

The query grind sets the tail: a g-bit grind's 99th percentile is about 4.6 times its mean of
2^g calls. Each point below holds at least 100 summed bits with the fewest queries for its grind
(commit and DEEP grinds 20), measured over the same 100 entropies; bytes are the example
statement's at grinds aside (`t1_row 6 <queries> 0 0 0 6 k25 compact transfer`), times from
`t1_grind_times` on a copy of `spec/t1/shape.txt` with its `queries` and `query_grind`.

| query grind | queries | summed bits | proof bytes | p99, 1 thread | p99, 4 threads |
|---:|---:|---:|---:|---:|---:|
| 16 | 29 | 102.67 | 64,676 | 2.40 s | 0.89 s |
| 18 | 28 | 101.69 | 62,554 | 2.22 s | 0.87 s |
| **20** | **27** | **100.70** | **60,582** | **2.71 s** | **0.95 s** |
| 22 | 27 | 102.70 | 60,582 | 3.27 s | 1.03 s |
| 24 | 26 | 101.71 | 58,885 | 7.73 s | 2.59 s |

A grind is Keccak, 52.8 ns a call here with AVX-512 and 179.6 ns with AVX2 alone, so on a
processor without AVX-512 a 24-bit grind's 99th percentile on one core is past 10 s. T1 keeps 20
bits, which stays within 10 s on one core with AVX2 or scalar Keccak.

## 7.4 How it is computed

Each committed matrix is extended to L once (`stark8::stark::rows::extend`), coset by coset in one
row-major transform per coset (`stark8::ntt::coset_rows`), and the extension serves the
commitment, the quotient on E (E's cosets are cosets of L) and DEEP. Keccak runs eight states at
a time (`stark8::keccak::permute_many`: AVX-512, AVX2, or eight scalar passes, chosen at run
time) for every grind, salt, leaf and node; the transform's butterflies run eight Goldilocks
elements an instruction with AVX-512 (`stark8::simd`). Every lane computes what the scalar code
computes, so the proof is the same bytes on every processor.

With the `std` feature (or its alias `parallel`) the prover runs on every core: cosets, quotient,
DEEP, leaves and every Merkle level are cut into runs on separate threads and joined in order
(`stark8::par`). A grind (`stark8::grind`) gives each thread its own run of 2^14 nonces a round,
stops at the first round with a hit and keeps that round's least, which is the nonce a sequential
search finds. So a proof's bytes do not depend on the thread count; CI re-emits `spec/t1` at one
thread and at four and compares them byte for byte. `NONOS_PROVER_THREADS` sets the count; by
default, every core. Without `std` the prover is one thread with scalar Keccak.

## 7.5 The attestation

At the format 8 set, 2^9 rows, one slot of a 256-slot tree, with `std`: 0.35 to 0.41 s on one
thread and 0.12 to 0.14 s on four, 112,677 bytes, verified in 3 ms
(`cargo build --release -p air8 --bin bench_attest8 --features stark8/std`); most of it is the
five 20-bit grinds.
