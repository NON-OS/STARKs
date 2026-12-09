<div align="center">

# NØNOS Shield · STARK

**A transparent STARK over Goldilocks, the shielded-transfer and attestation statements it proves,
and their verifiers: in Rust, in Python and on chain, with the soundness decided in Lean.**

No trusted setup · No pairing curve · No wrap · One field

</div>

> [!WARNING]
> **Pre-audit.** Nothing here has had an external audit. Do not put value you cannot lose behind it.

## What it is

A transfer proves that the spender owns two notes in the pool's tree, that their nullifiers are the
ones published, that its outputs and up to four queued public payments enter the tree, and that
value is conserved; an attestation proves that a measured image is enrolled. Each statement is an
AIR, proved by a hash-based STARK (format 8) and checked by a verifier that builds the AIR from the
public words. Soundness rests on Keccak and on proximity gaps for Reed-Solomon codes.
Goldilocks with challenges in F_p^3, a composition in masked chunks, DEEP with one row sum a
query, FRI at radix 8, Keccak-256 Merkle trees with salted leaves; the engine, `stark8`, is
`no_std` with no dependencies and proves on every core.

## Security

Every round's error is summed, each under the Johnson-radius proximity gaps of BCIKS20, every grind
one nonce and credited at its bits ([docs/03](docs/03-soundness.md)).

| set | rate | queries | summed bits | decided by |
|---|---|---:|---:|---|
| T1, the transfer on chain | 2^-7 | 23 | **100.24** | `Shield.T1.t1_summed_bits` (`lean/Shield/T1.lean`), no axioms |
| format 8, every AIR within its caps | 2^-3 | 54 | **100.39** | `stark_params/tests/format8.rs`; FORMAL `format8_sum_100` |

One named assumption, on DEEP's extra challenge, is the first item to audit
([docs/03](docs/03-soundness.md) section 3.4).

## Cost

The pinned T1 proof is at tree depth 26 (`spec/t1/MANIFEST.md`): 51,626 bytes, keccak256
`3206d969...ce03`. One verify of it through the entry, a real transaction on a fresh anvil chain,
costs 2,256,628 gas: 858,264 calldata and 1,398,364 execution; its calldata floor is 2,114,160
([docs/06](docs/06-gas.md); `python3 evm/redteam_chain.py --forged 1000`, run locally before a
push). It proves in 0.53 s at the median and 0.64 s at the 99th percentile on four threads, 1.37 s
and 1.72 s on one, on a 4-vCPU Xeon at 2.1 GHz with AVX-512, peak RSS 220 MB
([docs/07](docs/07-prover.md) section 7.1). The figures below are those of the depth 32 proof of
pin 04dacbb, the Yul rows as measured after 7ca771c.

| depth 32, pin 04dacbb | |
|---|---:|
| verify one transfer on chain, Yul (E 1,455,882) | 2,377,442 gas |
| the same in Vyper (E 2,951,009) | 3,872,569 gas |
| the calldata floor of any verifier of this proof | 2,272,400 gas |
| proof | 55,594 bytes |
| prover over 100 statements, median and 99th percentile: one thread; four (`t1_grind_times`, 4-core 2.1 GHz Xeon with AVX-512) | 1.83 s, 2.62 s; 0.71 s, 0.99 s |
| one proof of the example transfer: one thread; four (`redteam prove`, one run each, 4 vCPU Xeon at 2.10 GHz with AVX2) | 2.95 s; 1.23 s |

`python3 evm/measure_t1.py target/release/emit_t1_transfer` and `target/release/t1_grind_times
spec/t1/shape.txt 100` reproduce them at that pin ([docs/06](docs/06-gas.md), [docs/07](docs/07-prover.md)).

In a browser, at the depth 26 pin (`nox_prove_wasm`, the proof equal to `spec/t1/proof.bin` on every
run): one prove of the example transfer in HeadlessChrome 158 on a 4-core Xeon at 2.30 GHz (a cloud
container, AVX-512), five runs each.

| depth 26, `nox_prove_wasm`, Chromium | median | p90 |
|---|---:|---:|
| one thread | 8.858 s | 10.539 s |
| one thread, SIMD128 | 8.183 s | 8.715 s |
| Web Workers with SIMD128: one; two; four | 6.946 s; 4.609 s; 3.449 s | 7.469 s; 4.858 s; 3.490 s |

`node nox_prove_wasm/js/bench.mjs` and `js/bench-threads.mjs` reproduce them
([nox_prove_wasm](nox_prove_wasm/README.md)).

## Red team

`redteam bitflip` flips every bit of the pinned proof alone and verifies each forgery;
`redteam families` runs each forgery family. GitHub Actions does not run in this repository; both
run locally before every push to main (`target/release/redteam bitflip spec/t1/proof.bin
spec/t1/words.json`, `target/release/redteam families`).

| | single-bit forgeries | family forgeries (7 families) |
|---|---:|---:|
| pin 04dacbb, depth 32 proof (55,594 B) | 444,752, 0 accepted | 75,097, 0 accepted |
| pin 53a85e9, depth 26 proof (52,226 B), CI run 47983893008 | 417,808, 0 accepted | 71,729, 0 accepted |

At pin 04dacbb, `redteam chain` also sent 200 forged proofs to the verifier on a local anvil chain,
and every one reverted. From 696c81f CI ran it on every push, and now it runs locally before every
push, through the entry and the Yul verifier, on the pinned proof and on a user transfer
(`spec/t1-user`): at 53a85e9 (CI run 47983893008), 1,000 forged transactions for each, all
reverted, 0 accepted.

## Build, test, reproduce

    cargo build --release --workspace
    cargo test --release -p stark8 -p air8 -p nox_verify
    NONOS_PROVER_THREADS=4 target/release/emit_t1_transfer t1 && diff -r spec/t1 t1
    python3 ref/t1.py
    pip install -r evm/requirements.txt && (cd evm/tests && python -m pytest -q)
    (cd lean && lake build)

The local gate, `tools/check.sh`, runs the Lean build, the axiom check of
every Lemma U theorem, the Lean to Rust constant tests, the prover wipe
scan, 1,018 cases of the verifier fuzz through the Rust verifier, the chain
entry and the wasm module (titanoboa from `evm/requirements.txt`, in the
Python `NONOS_EVM_PYTHON` names) and the documentation standard. The
pre-push hook runs it once a clone sets `git config core.hooksPath .githooks`.

[docs/08](docs/08-reproducibility.md) lists every pin, its hash and the command that rebuilds it.

## Documentation

1. [Protocol](docs/01-protocol.md): fields, transcript, constraints, DEEP, grinds, parameter sets, wire
2. [Statements](docs/02-statements.md): the attestation and the transfer, their words and notes
3. [Soundness](docs/03-soundness.md): every round, the Lean theorems, the assumptions
4. [Zero knowledge](docs/04-zero-knowledge.md): the masks, the salts, the simulator
5. [Verifiers](docs/05-verifiers.md): Rust, Python, Vyper and Yul, the entry, generation
6. [Gas](docs/06-gas.md): the measured record
7. [Prover](docs/07-prover.md): time, memory, parallelism, the grinds
8. [Reproducibility](docs/08-reproducibility.md): pins, commands, CI
9. [Timing on secret values](docs/09-constant-time.md): the secret paths in Rust and wasm, what holds and what does not
10. [Claims](docs/10-claims.md): each public claim, its verdict, its file and line, its command

## Repository

`stark8/` the engine, `air8/` the statements, `nox_verify/` the gate (native and wasm), `ref/` the
reference verifier, `evm/` the on-chain verifiers, `lean/` the soundness theorems, `stark_params/`
the calculator, `t1lab/` the T1 emitter and measurements, `spec/` the pins, `ci/` the generators
and checks; each has a README. `nonos-stark/`, `stark_proofs/`, `nox_prover/` and `ocean/` are
format 7, the proof system behind the Sepolia pools and the kernel's gates, being replaced by
format 8; its reference is [stark_proofs/docs](stark_proofs/docs/00-what-is-proven.md).

The changes are in [CHANGELOG.md](CHANGELOG.md). Report a vulnerability privately through this
repository's **Security** tab. License: AGPL-3.0-or-later.
