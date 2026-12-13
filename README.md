<div align="center">

# NØNOS Shield · STARK

**A transparent STARK over Goldilocks, the shielded transfer it proves, and its verifiers in Rust,
in Python and on Ethereum, with every bit of soundness decided in Lean.**

No trusted setup · No pairing curve · No wrap · One field · 141.4 proven bits

</div>

> [!WARNING]
> **Pre-audit.** Nothing here has had an external audit. Do not put value you cannot lose behind it.

## At a glance

| | T2, the transfer set | T1, the previous set |
|---|---:|---:|
| summed soundness, Johnson radius (BCIKS20), Lean | **141.4 bits** | 100.24 bits |
| digest and transcript state | 280 bits (Keccak35) | 200 bits (Keccak25) |
| rate, queries, grinds | 2^-9, 27, 24/24/24 | 2^-7, 23, 20/20/20 |
| pinned proof | 70,116 bytes | 51,626 bytes |
| one verify on chain, the whole transaction | 3,305,132 gas | 2,256,628 gas |
| forged proofs on a local chain | 300 sent, 0 accepted | 1,000 sent, 0 accepted |
| every single-bit forgery of the pinned proof | 560,928, 0 accepted | 417,808 at an earlier pin, 0 accepted |

T2 is the set the shielded pool ([NON-OS/shielded-pool](https://github.com/NON-OS/shielded-pool))
proves and verifies. T1 stays pinned and checked for the record. Each number is measured; the
machine and the command for each are in the sections below.

## What it proves

A transfer proves that the spender owns two notes in the tree of the pool, that their nullifiers are
the ones published, that its three outputs and up to four queued public payments enter the tree,
and that value is conserved, in 80 public words ([docs/02](docs/02-statements.md)). An attestation
proves that a measured image is enrolled. Each statement is an AIR, proved by a hash-based STARK
(format 8) and checked by a verifier that builds the AIR from the public words.

Goldilocks with challenges in F_p^3; a composition in masked chunks; DEEP with one row sum a
query; FRI to a last layer sent in the clear; Merkle trees with salted leaves. The engine,
`stark8`, is `no_std`, has no dependencies, proves on every core, and writes the same bytes at
any thread count.

## Soundness

Every round is charged, summed, never maximised: composition, out of domain, DEEP, each fold,
the queries. Each is bounded under the Johnson-radius proximity gaps of BCIKS20, and each grind is
one nonce and credited at its bits. At T2 ([docs/03](docs/03-soundness.md) section 3.6):

| round | bits |
|---|---:|
| composition, 301 constraints | 183.8 |
| out of domain | 178.0 |
| DEEP, two lines, after a 24-bit grind | 145.9 |
| the fold, after a 24-bit grind | 144.1 |
| 27 queries at proximity m = 5, after a 24-bit grind | 141.8 |
| **sum** | **141.4** |

Lean decides each line of the argument from the constants of the set (`lean/Shield/T2.lean`):
the sum is below 2^-140 (`t2_clears_one_hundred_forty`) and between 2^-141.5 and 2^-141.4
(`t2_summed_bits`), both with no axioms. The
constants Lean uses are held to the Rust ones by `t1lab/tests/lean_set.rs`, so the theorem and
the prover cannot name different sets.

A hash with b output bits binds only while no collision is found, about 2^(b/2) calls, so plain
Keccak-256 caps any STARK at 128 bits. T2 hashes leaves, nodes and the transcript with
W(x) = K(x ‖ 0x00) ‖ K(x ‖ 0x01)[0..3], 280 bits from two Keccak-256 calls, so the hash is as wide
as the rounds (`the_hash_is_as_wide_as_the_rounds`, `birthday`).

What carries no bit: the up-to-capacity conjecture (disproved, ePrint 2025/2046, 2026/782), which
`stark_params` prints beside each sum for comparison only.

**Assumptions, to audit first** ([docs/03](docs/03-soundness.md) section 3.4):

1. Keccak-256 is a random oracle for Fiat-Shamir, the salts and the grinds.
2. **D, DEEP with δ.** The DEEP round folds the z and gz quotient pairs with one extra challenge δ
   and charges two lines. The bound is derived from BCIKS20 Theorem 1.6 over the 2-interleaved
   code; the derivation is written out in section 3.4 and has had no external review. It is the
   first item to audit.

## Cost on chain

Measured on a 4-vCPU Intel Xeon at 2.10 GHz (a cloud container), Foundry anvil 1.10.1 on
127.0.0.1, titanoboa from `evm/requirements.txt`:

| T2, `spec/t2/proof.bin` (70,116 bytes) | gas | command |
|---|---:|---|
| execution of the Yul verifier | 2,034,521 | `NONOS_SET=t2 pytest -s evm/tests/test_t1_yul_verifier.py` |
| execution through the entry | 2,149,108 | `NONOS_SET=t2 pytest -s evm/tests/test_t1_entry.py` |
| the whole transaction to the entry, anvil | 3,305,132 | `NONOS_SET=t2 python3 evm/redteam_chain.py --forged 300` |

The proof alone sets an EIP-7623 calldata floor near 2.8 million gas: a T2 transfer cannot cost
less than its bytes. The last FRI layer (256 coefficients) is summed in two parts of its own,
`T2Last1` and `T2Last2`; the unsplit verifier cost 3,470,550 for the same transaction
([docs/06](docs/06-gas.md) section 6.11).

## Prover

| threads | wall time | peak RSS | proof |
|---|---|---|---|
| 1 | 12.2 s | | byte for byte `spec/t2` |
| 4 | 3.6 s | 823 MiB | byte for byte `spec/t2` |

Measured on a 4-vCPU Intel Xeon at 2.10 GHz with
`NONOS_PROVER_THREADS=n target/release/emit_t2_transfer <dir>` (release build, wall clock
around the process; RSS from `getrusage` of the child). The proof does not depend on the thread
count.

## Red team

| | T2 | command |
|---|---:|---|
| every single bit of the pinned proof flipped alone, the full verifier | 560,928 refused, 0 accepted (850 s, 4 threads) | `target/release/redteam_t2` |
| forged proofs sent to the entry on a local anvil | 300 reverted, 0 accepted | `NONOS_SET=t2 python3 evm/redteam_chain.py --forged 300` |

At T1, `redteam bitflip` and `redteam families` gave 417,808 and 71,729 forgeries at an earlier
pin (52,226 bytes), 0 accepted, and `redteam chain` 1,000 forged transactions each on the pinned
and a user proof, all reverted. CI (`.github/workflows/ci.yml`) runs every red team above on
every push to main, the full T2 bit flip included, and `tools/check.sh` runs before each push.

## The gate and CI

CI (`.github/workflows/ci.yml`, GitHub Actions) runs every job on every push to main: the
engine, the Lean build, the reference, the fuzzers, the timing check, the T1 and T2 verifiers
on a local EVM and both red teams. `tools/check.sh` runs before every push (`.githooks/pre-push` once a clone sets
`git config core.hooksPath .githooks`):

- the Lean build, nothing admitted, and the axioms of every Lemma U, T1 and T2 theorem;
- the Lean to Rust constant tests, the T2 hash width included;
- the prover wipe scan;
- 1,018 cases of the verifier fuzz through the Rust verifier, the chain entry and the wasm module;
- every contract generator, at T1 and at T2, rewriting nothing;
- the T2 pin re-proved byte for byte, the Python reference at T2, the T2 chain verifier, and a
  strided T2 bit-flip red team;
- the 125-line ratchet on Rust files and the documentation standard.

`NONOS_EVM_PYTHON` names a Python with titanoboa (`evm/requirements.txt`).

## Build, test, reproduce

    cargo build --release --workspace
    cargo test --release -p stark8 -p air8 -p t1lab
    NONOS_PROVER_THREADS=4 target/release/emit_t2_transfer t2 && diff -r spec/t2 t2
    NONOS_SET=t2 python3 ref/t1.py
    pip install -r evm/requirements.txt && (cd evm/tests && NONOS_SET=t2 python -m pytest -q)
    (cd lean && lake build)
    tools/check.sh

[docs/08](docs/08-reproducibility.md) lists every pin, its hash and the command that rebuilds it.

## Documentation

1. [Protocol](docs/01-protocol.md): fields, transcript, constraints, DEEP, grinds, parameter sets, wire
2. [Statements](docs/02-statements.md): the attestation and the transfer, their words and notes
3. [Soundness](docs/03-soundness.md): every round, the Lean theorems, the assumptions
4. [Zero knowledge](docs/04-zero-knowledge.md): the masks, the salts, the simulator
5. [Verifiers](docs/05-verifiers.md): Rust, Python, Vyper and Yul, the entry, generation
6. [Gas](docs/06-gas.md): the measured record
7. [Prover](docs/07-prover.md): time, memory, parallelism, the grinds
8. [Reproducibility](docs/08-reproducibility.md): pins, commands, the gate
9. [Timing on secret values](docs/09-constant-time.md): the secret paths in Rust and wasm, what holds and what does not
10. [Claims](docs/10-claims.md): each public claim, its verdict, its file and line, its command

## Repository

| directory | what it holds |
|---|---|
| `stark8/` | the engine: field, FFT, Merkle, FRI, the Keccak25 and Keccak35 transcripts, the sets |
| `air8/` | the statements: the transfer (`shield`) and the attestation |
| `lean/` | the soundness theorems, Lemma U, T1 and T2 |
| `stark_params/` | the soundness calculator |
| `t1lab/` | the T1 and T2 emitters, red teams and measurements |
| `ref/` | the reference verifier in Python, every set |
| `evm/` | the on-chain verifiers: generated Yul and Vyper, the entries, the tests |
| `ci/` | the contract generators and the checks |
| `spec/` | the pins: proofs, words, known answers |
| `nox_verify/`, `nox_verify_wasm/`, `nox_prove_wasm/` | the gate natively and in wasm, the browser prover |

Each has a README. `nonos-stark/`, `stark_proofs/`, `nox_prover/` and `ocean/` are format 7, the
proof system behind the Sepolia pools and the kernel gates, being retired; its reference is
[stark_proofs/docs](stark_proofs/docs/00-what-is-proven.md).

## Open

- External audit of the whole system, assumption D first.
- A Vyper reference verifier at T2 (T1 has one; T2 is checked by the Yul verifier, the Rust
  verifier and the Python reference).
- The wasm verifier and the browser prover at T2.

The changes are in [CHANGELOG.md](CHANGELOG.md). Report a vulnerability privately through the
**Security** tab of this repository. License: AGPL-3.0-or-later.
