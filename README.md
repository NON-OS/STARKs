<div align="center">

# NØNOS Shield · STARK

**A transparent STARK over one 64-bit field, the private-payment and attestation circuits it
proves, and the verifiers that check them: in Rust, in Python, in Lean and on chain.**

Transparent STARK end to end · No wrap · No trusted setup · No pairing curve, no BN254 · One field · Machine-checked core

</div>

> [!WARNING]
> **Testnet, pre-audit.** The pool and its verifier run on the Sepolia test network. Nothing here
> has had an external audit. Do not put value you cannot lose behind it.

## What it is

A payment in the pool is a proof that the spender owns two notes in the pool's tree, that their
nullifiers are the ones published, and that the two new notes conserve value; an attestation is a
proof that a measured image is enrolled. Each statement is an AIR, proved by a hash-based STARK and
checked on chain by a verifier contract. Nothing rests on a setup ceremony, a pairing or an
elliptic curve: soundness rests on the hash and on proximity gaps for Reed-Solomon codes.

| | format 8 (current) |
|---|---|
| **Field** | Goldilocks, p = 2^64 - 2^32 + 1; challenges in F_p^3 = F_p[X]/(X^3 - 2), about 2^192 elements |
| **Argument** | AIR with constraints of any degree, a composition split into chunks, DEEP with one shared row sum, FRI at radix 8 |
| **Commitments** | Keccak-256 Merkle trees (25-byte digests at T1), salted leaves, one multiproof a tree |
| **Hash in the circuits** | Poseidon (attestation), Poseidon2 (transfer) |
| **Zero knowledge** | masked composition and salted leaves ([docs/21](docs/21-format8-zk-wire.md)) |
| **Engine** | `stark8`: `no_std`, no dependencies; the prover on every core, its bytes independent of the thread count |
| **Notes to the payee** | X-Wing (ML-KEM-768 + X25519) and ChaCha20-Poly1305 (`note_seal`): post-quantum note privacy |

## Security claim

The figure that counts is **summed**: every round's error added (composition, out of domain, DEEP,
each FRI fold, the queries), each charged under the Johnson-radius proximity gaps of BCIKS20 with
challenges in F_p^3, every grind credited at what a re-drawing prover pays.

| set | queries | rate | summed bits | proved by |
|---|---:|---|---:|---|
| format 8, every AIR within its caps | 54 | 2^-3 | **100.39** | `stark_params`, FORMAL `format8_sum_100` |
| T1, one transfer in one transaction | 25 | 2^-6 | **100.72** | `lean/Shield/T1.lean`, `t1_summed_bits`, no axioms |

The capacity heuristic (182 and 180 bits) assumes the up-to-capacity proximity conjecture, which
is disproved (ePrint 2025/2046, 2026/782); it is printed for comparison and is not a security
level. The DEEP batch's one named assumption is first in the audit scope
([docs/23](docs/23-format8-audit.md), [docs/27](docs/27-deep-delta.md)). Format 7, the previous
system, is at 76.66 to 78.29 summed bits; see [Format 7 and its consumers](#format-7-and-its-consumers).

## Verifier gas, one transfer in one transaction (T1)

Measured on a local EVM by `python3 evm/measure_t1.py`, which regenerates every figure
([docs/25](docs/25-t1-verifier.md)). E is execution gas; the total is EIP-7623's
21,000 + max(4z + 16n + E, 10z + 40n) over the call's 58,820 bytes of calldata.

| | Vyper | Yul |
|---|---:|---:|
| transcript | 109,339 | 29,237 |
| multiproofs, 4 trees | 857,595 | 396,747 |
| DEEP | 611,970 | 304,012 |
| FRI, 50 folds and the last layer | 664,268 | 378,240 |
| composition at z | 588,420 | 324,249 |
| calls between parts | 170,612 | 85,560 |
| **E** | **3,002,204** | **1,518,045** |
| **total, EIP-7623** | **3,938,248** | **2,454,089** |

The T1 prover on four threads: 2.41 s for the pinned statement; over 100 statements, a median of
6.51 s and a 99th percentile of 31.94 s, the 26-bit query grind's luck ([docs/25](docs/25-t1-verifier.md)).

## Build, prove, verify

    # build and test the format 8 engine, circuits and verifier gate
    cargo build --release --workspace
    cargo test --release -p stark8 -p air8 -p nox_verify

    # prove the pinned T1 transfer on four threads, byte for byte spec/t1
    cargo build --release -p t1lab --bin emit_t1_transfer
    NONOS_PROVER_THREADS=4 target/release/emit_t1_transfer out/t1 && diff -r spec/t1 out/t1

    # verify it with the reference verifier, and a pinned attestation
    python3 ref/t1.py
    python3 ref/verify8.py spec/attest8/kernel/proof.bin spec/attest8/kernel/publics.json

    # verify it on a local EVM, Vyper and Yul, and print every gas figure
    pip install -r evm/requirements.txt
    (cd evm && python -m pytest -q) && python3 evm/measure_t1.py target/release/emit_t1_transfer

    # the soundness of every set, and the Lean core
    cargo run -p stark_params --bin soundness
    (cd lean && lake build)

More in [docs/00-tutorials.md](docs/00-tutorials.md): a browser verifier, a wallet's proof, a
reproducible release build.

## Repository

| path | what it holds |
|---|---|
| [`stark8/`](stark8/README.md) | the format 8 engine |
| [`air8/`](air8/README.md) | the format 8 circuits: transfer, attestation |
| [`evm/`](evm/README.md) | the T1 verifier in Vyper and in Yul, the attestation verifier in Solidity, their tests |
| [`ref/`](ref/README.md) | the reference verifier in Python, run differentially against the gate |
| [`lean/`](lean/README.md) | the machine-checked core: soundness arithmetic, encodings, wiring |
| [`stark_params/`](stark_params/README.md) | the soundness calculator |
| [`nox_verify/`](nox_verify/README.md), [`nox_verify_wasm/`](nox_verify_wasm/README.md) | the verify-only gate, native and in a browser |
| [`t1lab/`](t1lab/README.md) | the T1 measurements and the pinned T1 proof's emitter |
| [`note_seal/`](note_seal/README.md) | the payee's sealed note data |
| [`spec/`](spec/README.md) | pinned proofs, words, known answers and parameter sets |
| [`ci/`](ci/README.md) | generators and checks CI runs |
| [`nonos-stark/`](nonos-stark/README.md), [`stark_proofs/`](stark_proofs/README.md), `nox_prover/`, `ocean/` | format 7: engine, circuits, wallet prover, Zig client |
| [`docs/`](docs/00-repository.md) | the specification, one subject a file |

## Benchmarks

Measured on a 4-core, 15 GB Linux machine with `python3 ci/bench.py --root .`, which proves one
transfer and one attestation at 1, 2 and 4 threads and under 2, 4 and 8 GB address-space limits,
reads each prover's own peak resident memory, and times a clean and an incremental build. A memory
limit is `RLIMIT_AS`, which counts reserved as well as resident pages. The format 7 rows at 4
threads ran beside other compilation and read about 10 s slower than an idle run. CI runs the
harness nightly, on demand and on release tags, and keeps the newest table as an artifact.

<!-- bench:begin -->
| statement | threads | memory limit | prover time | peak RSS | proof size |
|---|---:|---:|---:|---:|---:|
| transfer (37 words) | 1 | none | 188.0 s | 1309 MB | 117.7 kB |
| transfer (37 words) | 2 | none | 122.5 s | 1373 MB | 117.7 kB |
| transfer (37 words) | 4 | none | 53.6 s | 1340 MB | 117.7 kB |
| transfer (37 words) | 4 | 8 GB | 64.9 s | 1372 MB | 117.7 kB |
| transfer (37 words) | 4 | 4 GB | 59.6 s | 1339 MB | 117.7 kB |
| transfer (37 words) | 4 | 2 GB | 65.1 s | 1339 MB | 117.7 kB |
| attestation | 1 | none | 188.8 s | 1311 MB | 113.7 kB |
| attestation | 2 | none | 93.9 s | 1375 MB | 113.7 kB |
| attestation | 4 | none | 58.1 s | 1342 MB | 113.7 kB |
| attestation | 4 | 8 GB | 54.7 s | 1376 MB | 113.7 kB |
| attestation | 4 | 4 GB | 53.1 s | 1342 MB | 113.7 kB |
| attestation | 4 | 2 GB | 57.5 s | 1440 MB | 113.7 kB |
| attestation, format 8 | 1 | none | 3.0 s | 9 MB | 109.2 kB |
| attestation, format 8 | 2 | none | 2.5 s | 9 MB | 109.2 kB |
| attestation, format 8 | 4 | none | 2.4 s | 9 MB | 109.2 kB |
| attestation, format 8 | 4 | 8 GB | 2.4 s | 9 MB | 109.2 kB |
| attestation, format 8 | 4 | 4 GB | 2.4 s | 9 MB | 109.2 kB |
| attestation, format 8 | 4 | 2 GB | 2.4 s | 9 MB | 109.2 kB |

| build (4 jobs) | time |
|---|---:|
| clean workspace, release | 61 s |
| incremental, one engine file touched | 54 s |
<!-- bench:end -->

## Format 7 and its consumers

Format 7 draws its challenges from F_p^2, which caps each fold near 2^-80; it is restated at 76.66
to 78.29 summed bits (its query grind is chained in eight pieces and credited at its last,
NKA-2026-016, [docs/12](docs/12-soundness.md) section 3.5) and gets no transcript change. Every
consumer moves to format 8.

| consumer | where | format 7 use | status |
|---|---|---|---|
| `nonos-stark` | this repository | the format 7 engine | kept for the consumers below; new statements are format 8 (`stark8`) |
| `stark_proofs` | this repository | transfer, claim, activity and attestation circuits | moving to `air8` (transfer and attestation exist in format 8) |
| `nox_prover` | this repository | the wallet's spend prover | moving to the format 8 transfer (`air8::shield`) |
| `nox_verify` | this repository, pinned by kernel-full | boot and spawn gate verifier | carries format 8 beside it (`verify8`); the gate moves to format 8 attestation |
| the v2 pool | L1-Shield | the Solidity verifier, point A | superseded by the v3 pool on the format 8 T1 verifier (L1-Shield 239500f) |
| the v2 path | shield-core | wallet proving for the v2 pool | the v3 path proves with `stark8` and `air8`; v2 retires with the pool |
| attestation | stark-attest | the format 7 attestation point, if used | to confirm in that repository |

## Security

Report a vulnerability privately through this repository's **Security** tab ("Report a
vulnerability"), not in a public issue. The threat model is [THREAT.md](THREAT.md), the audit
scope [docs/23](docs/23-format8-audit.md).

## License

AGPL-3.0-or-later.
