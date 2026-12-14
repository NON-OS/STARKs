# 5. The verifiers

Every verifier takes the words of the statement from its caller, builds the AIR from them and
refuses anything outside one encoding. None takes a circuit, a key or a setup from the prover: the
proofs are transparent STARKs end to end, with no wrap into a succinct proof, no trusted setup and
no pairing curve.

| verifier | language | checks | where |
|---|---|---|---|
| the gate | Rust, `no_std` | the attestation and the transfer at the format 8 set, version 1 wire | `nox_verify::format8` |
| the engine | Rust | any AIR at any admitted set, either wire | `stark8::stark::verify_with`, `stark8::wire` |
| the reference | Python, standard library | the format 8 set, the T1 set and the T2 set (`NONOS_SET=t2`), written from the protocol rather than ported | `ref/` |
| on chain | Vyper 0.4.3 | the transfer at the T1 set, compact wire | `evm/vyper/t1_verifier.vy` |
| on chain | Yul in Solidity 0.8.28 | the same | `evm/src/T1VerifierYul.sol`, behind `evm/vyper/t1_entry.vy` |
| on chain, the pool verifier | Yul in Solidity 0.8.28 | the transfer at the T2 set, compact wire, 35-byte digests | `evm/src/T2VerifierYul.sol` and its 16 parts (17 calls: `T2Deep` carries the transcript), behind `evm/vyper/t2_entry.vy` |
| on chain, a measurement | Solidity with Yul | the attestation at rate 2^-12, 13 queries after a 28-bit grind, four-ary trees, 105.5 summed bits (`stark_params::points::EVM8_ATTEST`, `spec/evm8/attest`): 866,019 execution gas (`evm/tests/test_attest8.py`) | `evm/src/Attest8Verifier.sol` |

The family, what each checks, and the CI jobs (`.github/workflows/ci.yml`) that run them against
each other on every push:

```mermaid
flowchart LR
    subgraph RUST["Rust"]
        GATE["the gate, nox_verify::format8<br/>no_std, format 8 set, version 1 wire"]
        ENG["the engine, stark8::stark::verify_with<br/>any admitted AIR and set, either wire"]
        T1V["t1_verify_dir of t1lab<br/>the T1 transfer"]
    end
    WASM["nox_verify_wasm<br/>nox_verify as a wasm module,<br/>nv_verify_t1 for the T1 transfer"]
    REF["the reference, ref/<br/>Python standard library<br/>format 8, T1 and T2 sets"]
    subgraph CHAIN["on chain"]
        VY["Vyper 0.4.3<br/>evm/vyper/t1_verifier.vy, T1"]
        Y1["Yul, T1VerifierYul.sol<br/>behind t1_entry.vy, T1"]
        Y2["Yul, T2VerifierYul.sol and 16 parts<br/>behind t2_entry.vy, T2"]
    end
    GEN["ci/gen_vyper_*.py, ci/gen_yul_*.py<br/>from transfer_rules.vy and shape.txt"] --> VY
    GEN --> Y1
    GEN --> Y2
    J1{{"reference verifier, differential<br/>ref/differential.py, 158 cases"}}
    J2{{"every T1 verifier on the same cases<br/>ci/cross_verify.py, ci/diff_fuzz.py"}}
    J3{{"on-chain verifier on a local EVM<br/>every generator --check, EVM tests"}}
    J4{{"the T2 set<br/>T2 generators --check, ref at T2,<br/>T2 EVM tests, redteam_t2"}}
    GATE --- J1
    REF --- J1
    T1V --- J2
    WASM --- J2
    VY --- J2
    Y1 --- J2
    VY --- J3
    Y1 --- J3
    REF --- J4
    Y2 --- J4
```

## 5.1 The reference

`ref/` verifies every pinned proof and reproduces every challenge its `kat.txt` lists:
`python3 ref/t1.py` (the T1 transfer, 87 draws, and a flipped byte in each part refused),
`python3 ref/transfer8.py` (119 draws), `python3 ref/verify8.py` (the attestations).
`python3 ref/differential.py target/release/verify8_cases` runs the gate and the reference on
the pinned proofs and their mutants (flipped bytes, cut proofs, moved words, a fee at 2^61, an
asset limb past its width): 86 cases by default, 158 as `.github/workflows/ci.yml` runs it, and any
difference in acceptance or refusal class fails it. CI runs it on every push
(job "reference verifier, differential").

## 5.2 On chain

The T1 verifier checks, in order (the T2 verifier is the same generated code at the T2 set, with
35-byte digests and transcript, 27 positions, and the 256-coefficient last layer summed in
`T2Last1` and `T2Last2`, [06-gas.md](06-gas.md) section 6.11):

1. **The transcript** (`t1_replay.vy`, `T1Replay`): every word below p, the four amounts below
   2^61, the limbs of the asset below 2^56, 2^56 and 2^48, as `TransferAir::new` does; the
   statement, every root, claim and nonce absorbed as its wire bytes; the three grinds; α, z, the 60
   DEEP coefficients, the two β and the 23 positions drawn.
2. **The multiproofs** (`t1_merkle.vy`, `T1Merkle`): each of the four trees reaches its root from
   its distinct leaves, sorted by a generated network, with nothing left over. Each tree is one
   queue of nodes by heap index: the sibling of a node is the next queued node or the next
   digest on the wire, its parent goes to the back, and the walk ends at index 1.
3. **DEEP** (`t1_rows.vy`, `t1_deep.vy`, `T1Deep`): every claim and opened value below p; a
   query takes two row sums, against the γ at z and against the γ' at gz.
4. **FRI** (`t1_fri.vy`, `t1_last.vy`, `T1Fri`): each fold an inverse DFT of eight values and
   Horner in β / x, reduced lazily; the last fold equals the 32 coefficients of the last layer at
   its point.
5. **The composition identity at z**: H(z) from the two Poseidon2 lanes and the other transitions,
   the 251 row rules in four parts, the 14 periodic columns in barycentric form and the divisors in
   two batch inversions equals the chunks at z^(n - q - 1).

```mermaid
flowchart TD
    IN["proof bytes and 80 public words"] --> ENTRY["t1_entry.vy or t2_entry.vy in front of the Yul verifier<br/>constructed only on the pinned code hashes"]
    ENTRY --> S1["1. the transcript, T1Replay<br/>every word below p, amounts and limbs in range,<br/>three grinds, α, z, DEEP coefficients, β, positions"]
    S1 --> S2["2. the multiproofs, T1Merkle<br/>each of the four trees reaches its root"]
    S2 --> S3["3. DEEP, T1Deep<br/>two row sums a query, γ at z and γ' at gz"]
    S3 --> S4["4. FRI, T1Fri<br/>each fold, the last fold against the last layer"]
    S4 --> S5["5. the composition identity at z<br/>H(z) against the chunks at z^(n - q - 1)"]
    S5 --> OK["one ABI bool"]
```

The work is split into part contracts for the 24,576-byte code limit: 17 in Vyper, 15 calls to 14
contracts in Yul (`T1Deep` carries the transcript too, so its second call is warm). The top
contract holds the addresses of the parts as immutables and no state;
`evm/tests/test_no_privilege.py` scans every contract for storage writes, caller checks and
non-static calls.

**The entry.** `t1_entry.vy` is a thin Vyper `verify` in front of the Yul verifier. It is
constructed only on a verifier whose runtime code, with its part addresses zeroed, and the
runtime code of each part hash to the constants `ci/gen_vyper_entry.py` pins from compiling this
tree with solc 0.8.28, its optimizer tuned for call gas (`RUNS` in `evm/tests/evm.py`). A contract
answering true to any call cannot stand in for the verifier or for any part, nor can a verifier
wired to other parts, and no admitted contract holds a `SELFDESTRUCT`, so the one check at
construction holds for good (`evm/tests/test_t1_entry.py`). It calls the verifier through an
interface, so GAS is read directly before the STATICCALL, as an ERC-4337 validation requires
(ERC-7562, OP-012), and a reply that is not one ABI bool reverts.

**Generation.** The straight-line parts are written by `ci/gen_vyper_*.py` and `ci/gen_yul_*.py`
from the rules of the AIR (`evm/vyper/transfer_rules.vy`, emitted by `emit_vyper_transfer` of
`air8`) and from `spec/t1/shape.txt`, which records every count the encoding and the statement
depend on (width, chunks, queries, folds, the last layer, words, row sets, rules, where the amounts
and the asset sit). CI checks every committed part is the output of its generator. The Yul parts are checked
against the outputs of their Vyper counterparts, and both end to end on `spec/t1` and on tampering.

**Arithmetic.** Lazy reduction throughout: each Yul temporary carries a bound in multiples of p
(`ci/yulexpr.py`) and is reduced only where the bound requires it; the outputs of a fold stay below
8p and feed the extension products unreduced; the sums of DEEP take each product inline, a
coordinate of a product of canonical values below 2^131. The divisor of a row set is the polynomial
`Π (X - pt)`, its coefficients constants, evaluated at the powers of z computed once.

## 5.3 Differential fuzz on mutated proofs

`ci/verifier_fuzz.py` mutates the pinned T1 proof (`spec/t1`) and the user proof (`spec/t1-user`)
and judges every mutant twice: by the Rust verifier (`t1_verify_dir` of `t1lab`) and by the chain
entry (`t1_entry.vy` in front of the Yul verifier) under titanoboa. The classes, in turn: one bit
flipped, 2 to 16 bits flipped, truncated, extended, two opened leaves of one tree swapped, two
multiproof digests of one tree swapped, a public word changed, a public word written as itself
plus p; and the replays at another margin, both statements proved at margins 2 to 6, 8 and 9
with the rest of the T1 set (`emit_margins` of `t1lab`), each valid at its own margin. The two
valid proofs go in every batch of 500.

    cargo run --release -p t1lab --bin emit_margins -- MARGINS
    python3 ci/verifier_fuzz.py target/release/t1_verify_dir MARGINS --count 50000 --jobs 4 --seed 20261209

At STARKs `8253b83` plus this script: 100,414 cases, 100,000 mutants (12,400 to 12,600 a class)
and the 14 replays, every one refused by both; the 400 valid cases accepted by both; no case on
which the two disagree. Each worker runs under a 2 GiB address space cap and is replaced after
5,000 cases; the peak resident memory of a worker was 739 MiB.

The script records the gas of every accepted case. It is E, the execution gas of the
`t1_entry.verify` call frame, on the default fork of titanoboa (Prague), with the verifier parts
warm from earlier calls in the same process, and without the 21,000 and the calldata of a
transaction: 1,358,176 for `spec/t1` and 1,369,231 for `spec/t1-user`, 11,055 more, the same
difference as between the two Osaka figures of [6](06-gas.md). The cold E under Prague, the Osaka E and the gas of the whole
transaction are in [6](06-gas.md), each with its command.
