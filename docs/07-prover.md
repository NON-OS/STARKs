# 7. The prover

`stark8::stark::prove_with` over any admitted AIR. Measured on a 4-core 2.1 GHz Xeon with AVX-512
(eight threads oversubscribe it); `python3 evm/measure_t1.py target/release/emit_t1_transfer`
reproduces section 7.1, `target/release/t1_grind_times spec/t1/shape.txt 100` section 7.2.
The times and memory of sections 7.1 to 7.3 were measured on the depth 32 set of an earlier pin,
before the public history, but for the depth 26 rows below. The proof bytes of 7.3 are of the depth
26 code (they do not depend on the machine).
The T2 transfer, the set the pool verifies, is in section 7.7.

## 7.1 The pinned transfer

At depth 26 (`spec/t1`, at a commit before the public history), on a 4-vCPU Xeon at 2.1 GHz with
AVX-512 (a cloud container, load average about 1.5), `target/release/t1_grind_times
spec/t1/shape.txt N` with `NONOS_PROVER_THREADS` set, the release profile and `--features parallel`:

| threads | proofs | p50 | p90 | p99 | max |
|---:|---:|---:|---:|---:|---:|
| 4 | 100 | 0.53 s | 0.60 s | 0.64 s | 0.65 s |
| 1 | 40 | 1.37 s | 1.59 s | 1.72 s | 1.72 s |

The same machine runs NON-OS/shielded-pool `cargo run --release --example prove_bench -- 20`
(prove and self-verify, 4 threads) at a median of 0.53 s to 0.59 s and a 99th percentile of 0.63 s
to 0.71 s over three runs of 20, peak RSS 220 MB. These are the release figures. The rows below
are depth 32, at that earlier pin.

| threads | time | peak memory |
|---:|---:|---:|
| 1 | 3.60 s | 410 MB |
| 4 | 1.24 s | 411 MB |
| 8 | 1.43 s | 415 MB |

Without its grinds (`t1_row 7 23 0 0 0 6 k25 compact transfer`) the same shape takes 2.56 s on one
thread and 0.93 s on four. The rest is the four 20-bit grinds. Most of the memory is the
extensions of the trace and the composition on L, kept for every stage (section 7.4).

## 7.2 Across statements

The time of a proof is partly the luck of its statement: the least nonce of each grind is geometric
with mean 2^20, about a million Keccak calls, four grinds in all. `t1_grind_times` proves the
example transfer under 100 entropies (`t1 grind 0` to `t1 grind 99`):

| threads | p50 | p90 | p99 | mean | max |
|---:|---:|---:|---:|---:|---:|
| 1 | 2.74 s | 3.06 s | 3.52 s | 2.78 s | 3.55 s |
| 4 | 1.11 s | 1.21 s | 1.35 s | 1.12 s | 1.43 s |
| 1, AVX2 only | 4.05 s | 4.75 s | 5.75 s | 4.14 s | 5.90 s |
| 4, AVX2 only | 1.65 s | 1.87 s | 2.11 s | 1.66 s | 2.34 s |

The AVX2 rows run on the same processor with `NONOS_PROVER_SIMD=avx2` (section 7.4).

## 7.3 The query grind against the tail

The query grind sets the tail: the 99th percentile of a g-bit grind is about 4.6 times its mean of
2^g calls. Each point below holds at least 100 summed bits with the fewest queries for its grind
(commit and DEEP grinds 20), measured over the same 100 entropies; bytes are the example
statement with grinds aside (`t1_row 7 <queries> 0 0 0 6 k25 compact transfer`), times from
`t1_grind_times` on a copy of `spec/t1/shape.txt` with its `queries` and `query_grind`.

| query grind | queries | summed bits | proof bytes | p99, 1 thread | p99, 4 threads |
|---:|---:|---:|---:|---:|---:|
| 16 | 25 | 103.22 | 55,920 | 3.45 s | 1.33 s |
| 18 | 24 | 101.73 | 53,365 | 3.53 s | 1.20 s |
| **20** | **23** | **100.24** | **53,026** | **3.22 s** | **1.25 s** |
| 22 | 23 | 102.24 | 53,026 | 4.21 s | 1.76 s |
| 24 | 22 | 100.75 | 50,204 | 6.99 s | 2.44 s |

A grind is Keccak, 52.8 ns a call here with AVX-512 and 179.6 ns with AVX2 alone, so without
AVX-512 a 24-bit grind costs about 3.4 times as much and its 99th percentile on one core passes
10 s. T1 keeps 20 bits, which holds the AVX2 99th percentile on one core at 5.75 s (section 7.2).

## 7.4 How it is computed

Each committed matrix is extended to L once (`stark8::stark::rows::extend`), coset by coset in one
row-major transform per coset (`stark8::ntt::coset_rows`), and the extension serves the
commitment, the quotient on E (the cosets of E are cosets of L) and DEEP. Keccak runs eight states
at a time (`stark8::keccak::permute_many`: AVX-512, AVX2, or eight scalar passes, chosen at run
time) for every grind, salt, leaf and node; the butterflies of the transform run eight Goldilocks
elements an instruction with AVX-512 (`stark8::simd`). Every lane computes what the scalar code
computes, so the proof is the same bytes on every processor. `NONOS_PROVER_SIMD` set to `avx2` or
`scalar` caps the path below what the processor has (`stark8::simd::level`), to measure or test
it; `spec/t1` re-emitted at each level is the same bytes.

With the `std` feature (or its alias `parallel`) the prover runs on every core: cosets, quotient,
DEEP, leaves and every Merkle level are cut into runs on separate threads and joined in order
(`stark8::par`). A grind (`stark8::grind`) gives each thread its own run of 2^14 nonces a round,
stops at the first round with a hit and keeps the least of that round, which is the nonce a
sequential search finds. So the bytes of a proof do not depend on the thread count; CI re-emits
`spec/t1` at one thread and at four and compares them byte for byte. `NONOS_PROVER_THREADS` sets the
count; by default, every core. Without `std` the prover is one thread with scalar Keccak.

The stages of `prove_with` in their order (the stage names of `trace_stage` and `comp_stage` are
those of [09-constant-time.md](09-constant-time.md) section 9.5); the shaded stages are cut into
runs on separate threads by `stark8::par` and joined in order:

```mermaid
flowchart TD
    W["the trace, filled from the witness"] --> TS
    subgraph TS["trace_stage"]
        T1["the zero-knowledge rows"] --> T2["the interpolation of each column"]
        T2 --> T3["the extension over L, coset by coset<br/>stark8::ntt::coset_rows"]
        T3 --> T4["the salted trace tree: leaves, every Merkle level"]
    end
    TS --> A["draw α"]
    A --> CS
    subgraph CS["comp_stage"]
        C1["the quotient on E, cosets of L"] --> C2["its masked chunks and the mask G"]
        C2 --> C3["their extension"]
        C3 --> C4["the salted composition tree"]
    end
    CS --> Z["draw z, the values at z and gz"]
    Z --> DG["DEEP grind"]
    DG --> D["the DEEP polynomial plus G"]
    D --> F["FRI at radix 8: per fold a layer tree,<br/>a commit grind and β"]
    F --> QG["the last layer, the query grind"]
    QG --> O["openings at every query position"]
    K["stark8::keccak::permute_many<br/>eight Keccak states at a time:<br/>AVX-512, AVX2 or eight scalar passes,<br/>for every grind, salt, leaf and node"] -.-> T4
    K -.-> C4
    K -.-> DG
    K -.-> F
    K -.-> QG
    classDef par fill:#e8eef8,stroke:#4a6fa5
    class T3,T4,C1,C3,C4,D,F par
```

Each grind, on any number of threads, finds the nonce a sequential search finds:

```mermaid
flowchart LR
    R["a round"] --> S["each thread searches its own run<br/>of 2^14 nonces"]
    S --> H{"a hit in this round?"}
    H -- "no" --> R
    H -- "yes" --> L["keep the least hit of the round"]
    L --> N["the same nonce at every thread count,<br/>so the proof is the same bytes"]
```

## 7.5 The attestation

At the format 8 set, 2^9 rows, one slot of a 256-slot tree, with `std`: 0.35 to 0.41 s on one
thread and 0.12 to 0.14 s on four, 112,677 bytes, verified in 3 ms
(`cargo build --release -p air8 --bin bench_attest8 --features stark8/std`); most of it is the
five 20-bit grinds.

## 7.6 Forged proofs

`redteam bitflip` of `t1lab` flips every bit of the pinned proof alone and verifies each forgery;
`redteam families` makes forgeries by kind. CI runs both on every push to main (`.github/workflows/ci.yml`, job
"the red team against the pinned T1 proof"). At an earlier pin, before the
public history (tree depth 26, `spec/t1`):

| forgeries | made | accepted |
|---|---:|---:|
| single bit flips, every bit of the proof | 417,808 | 0 |
| a public input tampered | 320 | 0 |
| replayed against another statement | 2,000 | 0 |
| truncated or extended | 52,290 | 0 |
| query openings swapped | 759 | 0 |
| an out-of-domain value altered | 330 | 0 |
| a foreign FRI layer spliced in | 30 | 0 |
| a ground nonce replaced | 16,000 | 0 |


The same families run on the user transfer (`spec/t1-user`, 52,401 bytes): 320, 2,000, 52,465,
759, 330, 30 and 16,000 forgeries in the order above, 0 accepted. Beside them, false statements of
the user transfer proved anyway, by a prover that does not stop at its own checks
(`t1lab::redteam::statement`); a true statement proved the same way verifies first:

| false statement | made | accepted |
|---|---:|---:|
| each witness under `spec/t1-user/invalid` (wrong key, wrong path, wrong insert root, position past 8n + 3, unbalanced), against its true roots, four entropies | 20 | 0 |
| a public amount at 2^61 | 4 | 0, refused when the AIR is built from the words |
| one Poseidon2 lane cell moved inside a round | 32 | 0 |
| one held register moved | 19 | 0 |

A note named spent is the pool refusing a recorded nullifier: its statement is true, and no
proof of it is refused.

The wasm prover on malformed NPW1 (`ci/npw_redteam.py`, under wasmtime with a capped memory): the
counts of the bound and spent lists at their caps, past them and past 2^32, a cut at every word,
trailing bytes, a wrong header, dummy flags other than 0 and 1: 411 cases, each refused with its
buffer zeroed and read as the native parser reads it, at most 21 pages of memory on a refusal.
Before `Words::n`, a count or index read as 2^32 + k was cut to k on wasm32, so five such files
were proved in the browser and refused natively.

## 7.7 The T2 transfer

The T2 set ([03-soundness.md](03-soundness.md) section 3.6): rate 2^-9, a 2^20 domain, 27 queries,
every grind 24 bits. On a 4-vCPU Intel Xeon at 2.10 GHz,
`NONOS_PROVER_THREADS=n target/release/emit_t2_transfer <dir>` (release build, wall clock around
the process, RSS from `getrusage` of the child):

| threads | wall time | peak RSS | proof |
|---:|---:|---:|---|
| 1 | 12.2 s | | byte for byte `spec/t2` |
| 4 | 3.6 s | 823 MiB | byte for byte `spec/t2` |

The proof is 70,536 bytes at either thread count. `target/release/redteam_t2` flips each of its
564,288 bits alone through the full verifier: 0 accepted (421 s on 4 threads, a 4-vCPU Xeon at 2.10 GHz,
`target/release/redteam_t2 1`).
