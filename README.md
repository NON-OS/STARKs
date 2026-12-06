<div align="center">

# NØNOS Shield · STARK

**The proof system behind private payments on Ethereum, and the circuits it proves: a
transparent STARK over one 64-bit field, verified directly on chain.**

Transparent STARK end to end · No wrap · No trusted setup · No pairing curve, no BN254 · One field · Machine-checked core

</div>

> [!WARNING]
> **Testnet, pre-audit.** The pool and its verifier run on the Sepolia test network. Nothing here
> has had an external audit. Do not put value you cannot lose behind it.

<br/>

| | |
|---|---|
| **Field** | Goldilocks, p = 2^64 − 2^32 + 1, with F_p² = F_p[X]/(X² − 7) for every challenge |
| **Hash in the circuit** | Poseidon, width 8, rate 4, x^7, Cauchy MDS |
| **Commitments** | Keccak-256 Merkle trees, 32-byte digests |
| **Argument** | AIR over a two-row window, DEEP-FRI at radix 8, a two-round commitment for the copy constraint |
| **Proof format** | format 7: one shared set of query paths, the parameter set's identity in a 40-byte header |
| **On chain** | each payment's proof verified in Solidity by a compiled program image of its circuit |
| **Notes to the payee** | sealed with X-Wing (ML-KEM-768 + X25519) and ChaCha20-Poly1305: post-quantum note privacy |
| **Checked by** | Rust test suites with tamper tests and a cell-by-cell coverage audit, and a Lean core with no admitted proof |

## Contents

- [What is proven](docs/00-what-is-proven.md): the statements, their public words, where each is verified
- [Deployed](docs/00-deployed.md): the verifiers in service and what each pins
- [Soundness](#soundness) and [Benchmarks](#benchmarks), below
- [Tutorials](docs/00-tutorials.md): build, verify, prove, reproduce
- [Repository](docs/00-repository.md): what each directory holds
- [Security](#security)

---

## Soundness

The figure that counts is **summed**: every round's error added (composition, out of domain, DEEP,
one term per FRI fold, queries), each round charged under the Johnson-radius gaps bound of BCIKS20
with challenges in the stated field. `stark_params` computes it; `cargo run -p stark_params --bin
soundness` prints every point.

| system | point | queries | rate | summed, provable (Johnson radius, BCIKS20) | capacity heuristic¹ |
|---|---|---:|---|---:|---:|
| format 8 | every AIR within the caps (`spec/format8/params.txt`) | 54 | 2^-3 | **100.39 bits** | 182 bits |
| format 7 | A, the wallet's default | 19 | 2^-6 | **77.01 bits** | 126 bits |

¹ The capacity heuristic assumes the up-to-capacity proximity conjecture, which is disproved (ePrint
2025/2046, 2026/782). It is shown for comparison only and is not a security level.
| format 7 | A′ | 18 | 2^-6 | **77.14 bits** | 126 bits |
| format 7 | B | 17 | 2^-6 | **76.66 bits** | 126 bits |
| format 7 | attestation | 26 | 2^-6 | **78.29 bits** | 126 bits |

Format 8's figure is proved in Lean over its caps (FORMAL, `formal/Formal/Stark/Soundness.lean`,
`format8_sum_100`, `format8_sum_all`). Format 7 draws its challenges from F_p², which caps each fold
near 2^-80 and the sum near 78 bits however many queries it makes; it stays deployed on the test
network and is superseded by format 8. Its round-by-round arithmetic is in
[docs/12-soundness.md](docs/12-soundness.md) and `lean/Shield`; format 8's in
[docs/20-format8.md](docs/20-format8.md).

"Post-quantum" in this repository means one thing: the privacy of the notes sealed to a payee.

## Benchmarks

Measured on a 4-core, 15 GB Linux machine with `python3 ci/bench.py --root .`, which proves one
transfer and one attestation at 1, 2 and 4 threads and under 2, 4 and 8 GB address-space limits,
reads each prover's own peak resident memory, and times a clean and an incremental build. A memory
limit is `RLIMIT_AS`, which counts reserved as well as resident pages. Format 8 is the successor
proof system ([docs/20-format8.md](docs/20-format8.md)); the transfer's format 8 circuit is in
[docs/24](docs/24-transfer-air.md).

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

| | format 7 | format 8 |
|---|---:|---:|
| soundness, every round's error summed (Johnson radius, BCIKS20) | 76.66 to 78.29 bits | 100.39 bits |
| capacity heuristic (not a security level; its conjecture is disproved) | 126 bits | 182 bits |
| zero knowledge | yes | yes |
| attestation verifier | | 1.5 ms |
| on-chain verifier (measurement instrument) | | 872,780 execution gas and 57.7 kB of calldata for an attestation-sized proof at the on-chain set ([docs/22](docs/22-format8-on-chain.md)) |
| one transfer, one transaction | | 4,307,988 gas in Vyper, 3,108,223 in Yul, at 101.708 summed bits, proved in Lean (`lean/Shield/T1.lean`, no axioms), and 60.9 kB of calldata; 600k not reached ([docs/25](docs/25-t1-verifier.md)) |
| reference verifier | | Python, run differentially against the gate in CI ([ref/](ref/README.md)) |
| T1 prover, the pinned statement | | 19.09 s on 1 thread, 7.77 s on 4 (this statement's grinds ran long); expected 11.4 s and 5.7 s for any statement, 49 MB peak ([docs/25](docs/25-t1-verifier.md) section 4) |

The format 7 rows at 4 threads ran beside other compilation and read about 10 s slower than an idle
run (43 s for the transfer). CI runs the harness nightly, on demand and on release tags, and keeps
the newest table as an artifact; this section is updated from it.

## Format 7 and its consumers

Format 7 is restated at 76.66 to 78.29 summed bits (its query grind is chained in eight pieces and
credited at its last, NKA-2026-016, docs/12 section 3.5) and gets no transcript change; every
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
vulnerability"), not in a public issue.

## License

AGPL-3.0-or-later.
