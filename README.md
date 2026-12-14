<div align="center">

# NØNOS Shield · STARK

A transparent STARK over Goldilocks, the shielded transfer it proves, and its verifiers in Rust,
in Python and on Ethereum. The soundness bound is checked in Lean.

Hash-based, verified directly on Ethereum: 141.4 summed bits over the protocol rounds, 139.5 with the hash, both in Lean; a 70,536-byte proof; 3,466,782 gas.

</div>

> [!WARNING]
> **No external audit firm yet.** An adversarial review of this repository, the pool and the
> wallet found no way to steal, mint or freeze funds; its 23 findings, each with its status and the
> test that holds it, are in [docs/11-review.md](docs/11-review.md). Start with amounts you can lose.
> A forged proof is worth [the 8,000,000 NOX challenge](https://github.com/NON-OS/shielded-pool/blob/main/CHALLENGE.md): the pool holds a note that
> whoever breaks the proof system may take.

**On Ethereum mainnet.** The T2 verifier generated at `875988c` runs behind the NØNOS Shield pool
[`0xaFd32F7b0E40844257853473602F8Cb6570E21E2`](https://etherscan.io/address/0xaFd32F7b0E40844257853473602F8Cb6570E21E2):
`T2VerifierYul` at
[`0x1917056E12E6864B514f40D82d3c653c537A652A`](https://etherscan.io/address/0x1917056E12E6864B514f40D82d3c653c537A652A)
over its 16 Yul parts, the entry at
[`0x171be851f1652eCC627DB861daB590aA8a140b4A`](https://etherscan.io/address/0x171be851f1652eCC627DB861daB590aA8a140b4A),
deployed in blocks 26,627,829 to 26,627,896. Every address and the command that rebuilds them from
source are in [NON-OS/shielded-pool, docs/mainnet.md](https://github.com/NON-OS/shielded-pool/blob/main/docs/mainnet.md).
Verified: Etherscan 19 of 19 source contracts, Sourcify 19 of 19 (Poseidon2 is raw bytecode, pinned
by code hash).

The verifier generated here now also refuses a statement whose two nullifiers are equal, one note
spent twice ([`spec/t2-same-note`](spec/t2-same-note/MANIFEST.md)). The deployed verifier predates
that check; the pool refuses such a statement itself (`contracts/src/transfer.vy`, `"spent"`), and
it cannot be changed, so no deployed path accepts it. A new caller of the deployed verifier must
make the same check.

## At a glance

| | T2, the transfer set | T1, the previous set |
|---|---:|---:|
| summed soundness, Johnson radius (BCIKS20), Lean | **141.4 bits** | 100.24 bits |
| digest and transcript state | 280 bits (Keccak35) | 200 bits (Keccak25) |
| rate, queries, grinds | 2^-9, 27, 24/24/24 | 2^-7, 23, 20/20/20 |
| pinned proof | 70,536 bytes | 51,826 bytes |
| one verify on chain, the whole transaction | 3,466,782 gas | 2,387,945 gas |
| forged proofs on a local chain | 300 sent, 0 accepted | 1,000 sent, 0 accepted |
| every single-bit forgery of the pinned proof | 564,288, 0 accepted | 414,608, 0 accepted |

The 100.24 bits of T1 count no hash term. Its 200-bit digests put a collision near 2^100 hash
calls, so with that term T1 may fall just under 100 bits; this is not computed in Lean. T1 is
not a deployment set: the pool verifies T2 only. With the 280-bit hash at one unit of work
(`2^-140`), T2 gives 139.5 to 139.6 bits (`Shield.T2.t2_with_the_hash`). The notes themselves are
Poseidon2 digests of four Goldilocks words, about 256 bits, so their collision resistance is about
128 bits: that, not the proof, is the floor of the whole system.

Plain 32-byte Keccak caps any STARK near 128 bits, the cost of a collision. T2 widens every digest
and the transcript to 280 bits and moves the rate and the queries, and gains 41 summed bits for
18,710 more bytes of proof:

```mermaid
%%{init: {'theme':'neutral', 'themeVariables': {'xyChart': {'plotColorPalette': '#555555'}}}}%%
xychart-beta
    title "Summed bits (Lean) against proof size"
    x-axis ["T1: 51,826 bytes", "T2: 70,536 bytes"]
    y-axis "summed bits" 0 --> 150
    bar [100.24, 141.4]
```

T2 is the set the shielded pool ([NON-OS/shielded-pool](https://github.com/NON-OS/shielded-pool))
proves and verifies. T1 stays pinned and checked for the record. Each number is measured; the
machine and the command for each are in the sections below.

## How it fits together

A wallet proves a transfer off chain. The proof goes to the pool in one transaction, either by
`settle` from any address or, for a withdrawal, as an ERC-4337 user operation. The pool hands the
bytes to a thin Vyper entry, which calls the Yul verifier of the STARK; the verifier spreads its
work over 16 part contracts to stay under the 24,576-byte code limit
([docs/05](docs/05-verifiers.md), [docs/10](docs/10-claims.md) sections 10.2 to 10.4).

```mermaid
%%{init: {'theme':'neutral'}}%%
flowchart TB
    W["Wallet prover<br/>stark8, Rust"]
    W -->|"settle, from any address:<br/>proof of 70,536 B, 80 public words"| P["ShieldedPool"]
    W -->|"a withdrawal as a user operation"| E["EntryPoint v0.7"]
    E -->|"validateUserOp"| P
    P -->|"verify(proof, words)"| T["t2_entry.vy<br/>code hashes pinned"]
    T --> V["T2VerifierYul.sol"]
    V -->|"17 static calls"| S["16 Yul parts<br/>transcript, Merkle, DEEP,<br/>FRI, composition, last layer"]
```

The pool lives in [NON-OS/shielded-pool](https://github.com/NON-OS/shielded-pool); this repository
holds the proof system, the statement and the verifiers. `T2Deep` carries the transcript too, so
the verifier makes 17 calls to 16 contracts (`evm/tests/evm.py`, `evm/vyper/t2_entry.vy`).

## What it proves

A transfer proves that the spender owns two notes in the tree of the pool, that their nullifiers are
the ones published, that its three outputs and up to four queued public payments enter the tree,
and that value is conserved, in 80 public words ([docs/02](docs/02-statements.md)). An attestation
proves that a measured image is enrolled. Each statement is an AIR, proved by a hash-based STARK
(format 8) and checked by a verifier that builds the AIR from the public words.

Goldilocks with challenges in F_p^3; a composition in masked chunks; DEEP with a coefficient
for every column at each point; FRI to a last layer sent in the clear; Merkle trees with salted leaves. The engine,
`stark8`, is `no_std`, has no dependencies, proves on every core, and writes the same bytes at
any thread count.

## The proof pipeline at T2

Every figure below is a constant of the T2 set ([docs/01](docs/01-protocol.md) section 1.6,
[docs/02](docs/02-statements.md) section 2.2, [docs/03](docs/03-soundness.md) section 3.6).

```mermaid
%%{init: {'theme':'neutral'}}%%
flowchart TB
    A["Trace: 2^11 rows, 51 columns,<br/>the last 2q + 7 rows random"]
    B["Extension to 2^20 points, rate 2^-9"]
    C["Merkle commitment, Keccak35, salted leaves"]
    D["Composition of 301 constraints"]
    E["Out of domain and DEEP: z, gz and δ, 24-bit grind"]
    F["FRI: one fold, 24-bit grind"]
    G["27 queries after a 24-bit grind,<br/>last layer below degree 2^8"]
    H["Compact wire: 70,536 bytes"]
    A --> B --> C --> D --> E --> F --> G --> H
```

The transcript is a 280-bit Keccak35 state; every challenge is drawn from it in the order of
[docs/01](docs/01-protocol.md) section 1.2, and the `kat.txt` beside each pin lists every draw.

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

```mermaid
%%{init: {'theme':'neutral', 'themeVariables': {'xyChart': {'plotColorPalette': '#555555'}}}}%%
xychart-beta
    title "T2: bits of each round and of the sum (docs/03 section 3.6)"
    x-axis ["composition", "out of domain", "DEEP", "fold", "queries", "sum"]
    y-axis "bits" 130 --> 190
    bar [183.8, 178.0, 145.9, 144.1, 141.8, 141.4]
```

The sum sits below its weakest round because the errors add: the query round binds, and the
others take the last few tenths of a bit.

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

## What is trusted

| Assumed (docs/03 section 3.4) | Checked by machine | Absent |
|---|---|---|
| Keccak-256 as a random oracle: Fiat-Shamir, salts, grinds | the arithmetic of the sum, in Lean, with no axioms | trusted setup or ceremony |
| proximity gaps up to the Johnson radius (BCIKS20), m = 5 | the Rust constants held to Lean (`t1lab/tests/lean_set.rs`) | pairing curve |
| DEEP as one affine space, BCIKS20 Theorem 1.6 as stated, at every set | the contract code hashes, pinned in the entry | admin, owner, upgrade or pause key |
| a grind of g bits costs 2^g hashes | | operator or required relayer |

Assumptions, to audit first ([docs/03](docs/03-soundness.md) section 3.4):

1. Keccak-256 is a random oracle for Fiat-Shamir, the salts and the grinds.
2. Proximity gaps up to the Johnson radius, as BCIKS20 proves them. The DEEP round of every set,
   format 8, T1 and T2, draws a coefficient for each column at z and another at gz, so its
   coefficients are uniform on an affine space and Theorem 1.6 applies as stated. Assumption D,
   the argument for one coefficient a column shared by z and gz, is no longer used by any set
   (section 3.4 keeps it as history).

The absence of an admin key, an operator and a required relayer is a property of the pool and its
contracts, each held by a test ([docs/10](docs/10-claims.md) sections 10.3 and 10.4).

## Privacy

Anonymity set. A spend proves that each input sits somewhere under a root of the note tree: a
binary Poseidon2 tree of depth 26, so up to 2^26 leaves, and a membership path of exactly 26
levels ([docs/02](docs/02-statements.md) section 2.2). The position is a private witness. The set
a spend hides in is every note in the tree under the root it names, so it grows with use of the
pool, not with its capacity.

What the chain sees, and what it does not ([docs/02](docs/02-statements.md) section 2.2,
[docs/10](docs/10-claims.md) section 10.4):

| public | hidden |
|---|---|
| the sender of the transaction: the user, a third party paid by the relay, or an ERC-4337 bundler | which notes are spent, and their positions in the tree |
| the two nullifiers and the three output commitments | the values of the spent and created notes |
| the roots, the insert index and the queue leaves | the owners and recipients of the notes |
| fee, tip, and any public amount in (deposit) or out (withdrawal) | the spending key and every key derived from it |
| the asset of the transfer, as three limbs | the link between a deposit and the spend of its note |

A withdrawal through ERC-4337 is paid from the note, so no account of the user appears on chain;
against the network, the privacy of the user rests on how the operation reaches a bundler.

Zero knowledge, and its evidence ([docs/04](docs/04-zero-knowledge.md),
[docs/10](docs/10-claims.md) section 10.6):

- The last 2q + 7 rows of every trace column are random. Lemma U, checked in Lean
  (`lean/Shield/LemmaU`), shows the values a column reveals are uniform once the map from those
  rows has full rank. `zk_rank` computes it: 60 of 60 at T2 (27 queries), 52 of 52 at T1.
- The composition and FRI carry their own masks; every Merkle leaf carries two fresh salts, so an
  unopened digest says nothing of its row.
- At 2q + 2 on the T1 AIR, `zk_leak` finds no linear form of the witness fixed by what a proof
  shows; that bound is a test, not part of the claim.
- The prover clears its entropy and everything derived from it after a proof, and CI holds the
  compiled prover paths to no branch on a secret ([docs/09](docs/09-constant-time.md)).

```
cargo test --release -p stark8 --test zk_rank
cargo test --release -p t1lab --test zk_leak
```

## Security standards

Each line is a fact recorded in the documents, with the place it is recorded.

| standard | how it is met | where |
|---|---|---|
| proven soundness | 141.4 summed bits from published bounds (BCIKS20, Johnson radius), every round added | [docs/03](docs/03-soundness.md) section 3.6 |
| machine-checked arithmetic | Lean decides the sum, no axioms; any axiom beyond propext and Quot.sound fails CI | `lean/Shield/T2.lean`, `ci/check_axioms.py` |
| no conjecture carries a bit | the capacity heuristic is printed for comparison only | [docs/03](docs/03-soundness.md) section 3.4 |
| hash as wide as the rounds | 280-bit digests and transcript, a collision at about 2^140 calls | [docs/03](docs/03-soundness.md) section 3.6 |
| red team | 564,288 single-bit forgeries and 300 forged transactions, 0 accepted | [docs/10](docs/10-claims.md) section 10.5 |
| ERC-4337 validation (ERC-7562) | no GAS opcode in the verifier calls (OP-012); calls ask for `not(0)` gas under EIP-150 | [docs/06](docs/06-gas.md) section 6.11, `evm/tests/test_gas_opcode.py` |
| calldata floor (EIP-7623) | the floor of the 70,536-byte proof, near 2.8 million gas, counted in every figure | [docs/06](docs/06-gas.md) section 6.11 |
| transaction gas cap (EIP-7825) | one verify, 3,466,782 gas, under the cap of 16,777,216 | [docs/10](docs/10-claims.md) section 10.2 |
| no privilege | no storage write, caller check or non-static call in any verifier contract | `evm/tests/test_no_privilege.py` |
| reproducible bytes | the T2 pin re-proved byte for byte at one and four threads; every contract the output of its generator, its code hash pinned | [docs/08](docs/08-reproducibility.md) |
| timing on secrets | no branch on a secret in the compiled prover paths, checked in CI | [docs/09](docs/09-constant-time.md) |
| audit | none yet | [Open](#open) |

## Compared with other systems

| system | trusted setup | proof system | hardness assumption | proof size | on-chain verify gas | admin or upgrade keys | relayer needed |
|---|---|---|---|---|---|---|---|
| Groth16 pool on Ethereum, Tornado Cash style | circuit-specific (Groth16) | Groth16 on BN254 | pairing, discrete log | 3 group elements: 256 B uncompressed, 128 B compressed | about 200k to 300k, computed below | - | optional, to pay gas for a fresh address |
| Zcash Sapling | MPC ceremony (Powers of Tau and a Sapling phase) | Groth16 on BLS12-381 | pairing, discrete log | 192 B a spend or output proof | not on Ethereum | not a contract: network upgrades | not a contract |
| Zcash Orchard | none | Halo 2, inner product argument on Pallas and Vesta | discrete log | grows with the number of actions ([protocol specification](https://zips.z.cash/protocol/protocol.pdf)) | not on Ethereum | not a contract: network upgrades | not a contract |
| Aztec | universal (KZG, Aztec Ignition ceremony) | PLONK family on BN254, a rollup | pairing, discrete log | - | one proof for a batch, published by the project ([aztec.network](https://aztec.network)) | - | - |
| Railgun | circuit-specific (Groth16) | Groth16 on BN254 | pairing, discrete log | 256 B uncompressed | about 200k to 300k, computed below | - | - |
| this system, measured | none | STARK, FRI over Goldilocks, Keccak-256 | hash only | 70,536 B | 3,466,782, the whole transaction | none ([docs/10](docs/10-claims.md) section 10.3) | no ([docs/10](docs/10-claims.md) section 10.4) |

The last row is measured here: `NONOS_SET=t2 python3 evm/redteam_chain.py --forged 300` for the
gas, `spec/t2/proof.bin` for the size ([Cost on chain](#cost-on-chain)). The other rows are not
measured here; they state published properties of each proof system, and a dash marks a figure
that is not a published constant.

The Groth16 gas is computed, not measured. A Groth16 verify on the EVM is one check of a product
of four pairings: 45,000 + 4 × 34,000 = 181,000 gas at the prices of EIP-1108, plus one ECMUL
(6,000) and one ECADD (150) a public input, before the calldata and the 21,000 of the transaction.

The trade is plain: a pairing-based proof is two orders of magnitude smaller and its verify
costs less than a tenth of the gas, but it rests on a setup and on discrete log over a pairing
curve. This system rests on a hash alone, with no setup and no curve, and pays for it in bytes:
the EIP-7623 floor of the proof alone is near 2.8 million gas. Hash-only assumptions are not broken by the known quantum
algorithms for discrete log; no quantum security level is claimed here.

## Cost on chain

Measured on a 4-vCPU Intel Xeon at 2.10 GHz (a cloud container), Foundry anvil 1.10.1 on
127.0.0.1, titanoboa from `evm/requirements.lock`:

| T2, `spec/t2/proof.bin` (70,536 bytes) | gas | command |
|---|---:|---|
| execution of the Yul verifier | 2,189,365 | `NONOS_SET=t2 pytest -s evm/tests/test_t1_yul_verifier.py` |
| execution through the entry | 2,304,030 | `NONOS_SET=t2 pytest -s evm/tests/test_t1_entry.py` |
| the whole transaction to the entry, anvil | 3,466,782 | `NONOS_SET=t2 python3 evm/redteam_chain.py --forged 300` |

These are the figures of the verifier on mainnet. The verifier this repository generates also
refuses two equal nullifiers, for 80 gas more: 2,189,445, 2,304,110 and 3,466,862
([docs/06](docs/06-gas.md) section 6.11).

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
count ([docs/07](docs/07-prover.md)).

## Red team

| | T2 | command |
|---|---:|---|
| every single bit of the pinned proof flipped alone, the full verifier | 564,288 refused, 0 accepted (421 s, 4 threads) | `target/release/redteam_t2` |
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
- the prover wipe scan, and the build of `ct_probe`, the timing probe;
- 1,018 cases of the verifier fuzz through the Rust verifier, the chain entry and the wasm module;
- every contract generator, at T1 and at T2, rewriting nothing;
- the T2 pin re-proved byte for byte, the Python reference at T2, the T2 chain verifier, and a
  strided T2 bit-flip red team;
- the 125-line ratchet on Rust files and the documentation standard.

`NONOS_EVM_PYTHON` names a Python with titanoboa (`evm/requirements.lock`).

## Build, test, reproduce

    cargo build --release --workspace
    cargo test --release -p stark8 -p air8 -p t1lab
    NONOS_PROVER_THREADS=4 target/release/emit_t2_transfer t2 && diff -r spec/t2 t2
    NONOS_SET=t2 python3 ref/t1.py
    pip install --require-hashes -r evm/requirements.lock && (cd evm/tests && NONOS_SET=t2 python -m pytest -q)
    (cd lean && lake build)
    tools/check.sh

[docs/08](docs/08-reproducibility.md) lists every pin, its hash and the command that rebuilds it.

## Documentation

[docs/README.md](docs/README.md) maps the documents and how they depend on each other.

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

- External audit of the whole system.
- A Vyper reference verifier at T2 (T1 has one; T2 is checked by the Yul verifier, the Rust
  verifier and the Python reference).
- The wasm verifier and the browser prover at T2.

## References

Proof systems and soundness:

- E. Ben-Sasson, D. Carmon, Y. Ishai, S. Kopparty, S. Saraf. *Proximity Gaps for Reed-Solomon
  Codes.* FOCS 2020. [ePrint 2020/654](https://eprint.iacr.org/2020/654). Cited as BCIKS20.
- E. Ben-Sasson, I. Bentov, Y. Horesh, M. Riabzev. *Fast Reed-Solomon Interactive Oracle Proofs of
  Proximity.* ICALP 2018. [doi:10.4230/LIPIcs.ICALP.2018.14](https://doi.org/10.4230/LIPIcs.ICALP.2018.14). FRI.
- E. Ben-Sasson, I. Bentov, Y. Horesh, M. Riabzev. *Scalable, transparent, and post-quantum
  secure computational integrity.* [ePrint 2018/046](https://eprint.iacr.org/2018/046). STARK.
- E. Ben-Sasson, L. Goldberg, S. Kopparty, S. Saraf. *DEEP-FRI: Sampling Outside the Box Improves
  Soundness.* ITCS 2020. [ePrint 2019/336](https://eprint.iacr.org/2019/336).
- StarkWare. *ethSTARK Documentation.* [ePrint 2021/582](https://eprint.iacr.org/2021/582).
- U. Haböck. *A summary on the FRI low degree test.* [ePrint 2022/1216](https://eprint.iacr.org/2022/1216).
- The up-to-capacity conjecture, disproved: [ePrint 2025/2046](https://eprint.iacr.org/2025/2046),
  [ePrint 2026/782](https://eprint.iacr.org/2026/782).

Random oracles and Fiat-Shamir:

- A. Fiat, A. Shamir. *How to Prove Yourself: Practical Solutions to Identification and Signature
  Problems.* CRYPTO 1986. [doi:10.1007/3-540-47721-7_12](https://doi.org/10.1007/3-540-47721-7_12).
- M. Bellare, P. Rogaway. *Random Oracles are Practical: A Paradigm for Designing Efficient
  Protocols.* ACM CCS 1993. [doi:10.1145/168588.168596](https://doi.org/10.1145/168588.168596).

Hashes in the circuit:

- L. Grassi, D. Khovratovich, M. Schofnegger. *Poseidon2: A Faster Version of the Poseidon Hash
  Function.* AFRICACRYPT 2023. [ePrint 2023/323](https://eprint.iacr.org/2023/323).

Systems compared:

- J. Groth. *On the Size of Pairing-Based Non-interactive Arguments.* EUROCRYPT 2016.
  [ePrint 2016/260](https://eprint.iacr.org/2016/260).
- S. Bowe, J. Grigg, D. Hopwood. *Recursive Proof Composition without a Trusted Setup.*
  [ePrint 2019/1021](https://eprint.iacr.org/2019/1021). Halo.
- Zcash Protocol Specification. [zips.z.cash/protocol/protocol.pdf](https://zips.z.cash/protocol/protocol.pdf).

Ethereum standards:

- [ERC-4337](https://eips.ethereum.org/EIPS/eip-4337): account abstraction through an alternative mempool.
- [ERC-7562](https://eips.ethereum.org/EIPS/eip-7562): validation scope rules for account abstraction.
- [EIP-150](https://eips.ethereum.org/EIPS/eip-150): gas cost changes for IO-heavy operations, the 63/64 rule.
- [EIP-197](https://eips.ethereum.org/EIPS/eip-197) and [EIP-1108](https://eips.ethereum.org/EIPS/eip-1108): the BN254 pairing precompile and its repricing.
- [EIP-2929](https://eips.ethereum.org/EIPS/eip-2929): cold and warm access costs.
- [EIP-7623](https://eips.ethereum.org/EIPS/eip-7623): the calldata floor.
- [EIP-7825](https://eips.ethereum.org/EIPS/eip-7825): the transaction gas limit cap.
- [EIP-7883](https://eips.ethereum.org/EIPS/eip-7883): the MODEXP repricing.

The changes are in [CHANGELOG.md](CHANGELOG.md). Report a vulnerability privately through the
**Security** tab of this repository. License: AGPL-3.0-or-later.
