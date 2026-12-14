# 8. Reproducibility

Every pinned proof is written by an emitter from fixed entropy, deterministically, and its bytes do
not depend on the thread count. Every generated contract is the output of its generator. The
gate run before every push (`tools/check.sh`, section 8.3) re-proves the T2 pin and checks every
generator at T1 and T2; each command below runs from the repository root.

## 8.1 Pins

| pin | bytes | keccak256 | written by |
|---|---:|---|---|
| `spec/t2/proof.bin`, the transfer at T2, tree depth 26 | 70,536 | `2902338bff3c9d7ca9019374b2abfbf89a4dd11d2cc7e390a3e929689f339538` | `emit_t2_transfer` of `t1lab` |
| `spec/t2-same-note/proof.bin`, one note spent twice at T2, the vector every verifier refuses | 70,536 | `03d1258b920c32b69230d0b7a2c06c0327a0e9474bd4589df62c50717f300ee0` | `emit_t2_same_note` of `t1lab`, feature `forge` |
| `spec/t1/proof.bin`, the transfer at T1, tree depth 26 | 51,826 | `16f0ab0fde41d8a5a505ca7550bf1cbc071c50a948afcfca90e0db69fe1808da` | `emit_t1_transfer` of `t1lab` |
| `spec/transfer8/proof.bin`, the transfer at the format 8 set | 170,653 | `95fb5b4d57d34c7f1127c2c87323f2b23eb8b7c3eaa4ad342e0a4e68ce60ca8d` | `emit_transfer8` of `air8` |
| `spec/attest8/kernel/proof.bin` | 112,677 | `1d166f8e49f47a7b54c59d5dd5665742c1023f2dee330ce9a3e3ba6e3c499d55` | `emit_attest8` of `air8` |
| `spec/attest8/capsule/proof.bin` | 112,677 | `bf9483a52aa08075483464485166745ab1919816196b122679be374d2bc02644` | the same |
| `spec/attest8/bootloader/proof.bin` | 112,677 | `296b26ac4f8e13b39ca349702459c775cc0eb9c0f1cd111fe52918ace4d9cf67` | the same |

Beside each proof: its words (`words.json`), every challenge its transcript draws (`kat.txt`) and
a manifest with its set and hash. `spec/t2/shape.txt` and `spec/t1/shape.txt` hold the T2 and T1 sets and every count its
encoding and statement depend on. Known answers for the hashes: `spec/poseidon2/vectors.json`
(permutation, compression, the empty tree at every height) and `spec/shield/vectors.json` (notes:
nk, pk, owner tag, commitment, nullifier).

```mermaid
flowchart LR
    subgraph EMIT["emitter, fixed entropy"]
        E2["emit_t2_transfer"]
        E1["emit_t1_transfer"]
        E8["emit_transfer8"]
        EA["emit_attest8"]
    end
    subgraph PIN["pinned in spec/"]
        P2["spec/t2/proof.bin<br/>70,536 bytes"]
        P1["spec/t1/proof.bin<br/>51,826 bytes"]
        P8["spec/transfer8/proof.bin<br/>170,653 bytes"]
        PA["spec/attest8/{kernel, capsule, bootloader}<br/>112,677 bytes each"]
    end
    E2 --> P2
    E1 --> P1
    E8 --> P8
    EA --> PA
    P2 --> H2["keccak256 2902338b..."]
    P1 --> H1["keccak256 16f0ab0f..."]
    P8 --> H8["keccak256 95fb5b4d..."]
    PA --> HA["keccak256 1d166f8e...,<br/>bf9483a5..., 296b26ac..."]
    P2 --- B["beside each proof: words.json,<br/>kat.txt, a manifest with its set and hash"]
    RE["re-emit at NONOS_PROVER_THREADS 1 and 4,<br/>then diff -r against the pin"] -.-> P2
    RE -.-> P1
```

## 8.2 Commands

    # the T2 pin, byte for byte, the reference and the chain verifier at T2
    cargo build --release -p t1lab --bin emit_t2_transfer --bin redteam_t2
    for n in 1 4; do NONOS_PROVER_THREADS=$n target/release/emit_t2_transfer t2-$n && diff -r spec/t2 t2-$n; done
    NONOS_SET=t2 python3 ref/t1.py
    (cd evm/tests && NONOS_SET=t2 python -m pytest -q test_t1_yul_verifier.py test_t1_entry.py test_cold_calls.py)
    target/release/redteam_t2

    # the T1 pin, byte for byte, at one thread and at four
    cargo build --release -p t1lab --bin emit_t1_transfer
    for n in 1 4; do NONOS_PROVER_THREADS=$n target/release/emit_t1_transfer t1-$n && diff -r spec/t1 t1-$n; done

    # the format 8 pins and the hash vectors
    cargo test --release -p air8 --test transfer8_spec --test shield_spec --test kat

    # the reference verifier on every pin, and the differential run against the gate
    python3 ref/t1.py && python3 ref/transfer8.py && python3 ref/kat.py
    python3 ref/poseidon2.py && python3 ref/shield.py
    cargo build --release -p nox_verify --bin verify8_cases
    python3 ref/differential.py target/release/verify8_cases

    # every generated contract is the output of its generator, at T1 and at T2
    tools/check.sh    # the generator block runs each at both sets

    # the verifiers on a local EVM
    pip install --require-hashes -r evm/requirements.lock && (cd evm/tests && python -m pytest -q)

    # the soundness theorems
    (cd lean && lake build)

    # the format 8 binaries, built clean twice from two trees, identical
    python3 ci/reproduce8.py

## 8.3 The gate and the CI record

CI (`.github/workflows/ci.yml`, GitHub Actions) runs the jobs below on every push to main, the
T2 job included. `tools/check.sh` runs before every push, through
`.githooks/pre-push`: the Lean build, nothing admitted, the axioms, the Lean to Rust bindings,
the wipe scan, a fixed slice of the verifier fuzz, every generator at T1 and T2, the T2 pin
re-proved and compared, the reference and the chain verifier at T2, a strided T2 bit-flip red
team, the line ratchet and the documentation standard. Each CI job is runnable locally by its commands:

```mermaid
flowchart LR
    DEV["a push"] --> HOOK[".githooks/pre-push"]
    HOOK --> GATE["tools/check.sh"]
    GATE --> G1["the Lean build, nothing admitted, the axioms,<br/>the Lean to Rust bindings"]
    GATE --> G2["the wipe scan, a fixed slice of the verifier fuzz"]
    GATE --> G3["every generator at T1 and T2"]
    GATE --> G4["the T2 pin re-proved and compared,<br/>the reference and the chain verifier at T2,<br/>a strided T2 bit-flip red team"]
    GATE --> G5["the line ratchet"]
    GATE --> G6["the documentation standard"]
    DEV --> MAIN["main"]
    MAIN --> CI[".github/workflows/ci.yml, every push to main"]
    CI --> C1["hygiene, format 8 engine, soundness calculator"]
    CI --> C2["reference verifier, differential; format 8 builds"]
    CI --> C3["fuzz, timing"]
    CI --> C4["on-chain verifier, lean"]
    CI --> C5["T2: every T2 generator --check, the pin at 1 and 4 threads,<br/>the reference, EVM tests, 300 forged transactions,<br/>every 64th single-bit forgery, 8,817"]
    G1 -. "also in CI" .- C4
    G3 -. "also in CI" .- C4
    G3 -. "also in CI" .- C5
    G4 -. "strided here, every bit in CI" .- C5
    G6 -. "also in CI" .- C1
```

| job | checks |
|---|---|
| hygiene | each quantity has one home (`ci/one_home.py`); the vectors of the clients agree (`ci/vector_agree.py`); the documentation standard (`ci/docs_standard.py`) |
| format 8 engine | `stark8` and `air8` tests, the format 8 pins and hash vectors re-emitted and compared among them; `stark8` built for a target without `std` |
| soundness calculator | `stark_params` tests: every admitted instance clears 100 summed bits |
| reference verifier, differential | every `ref/` check above; the T1 pin at one and four threads |
| format 8 builds | `ci/reproduce8.py`: identical binaries, each clean build within its limit |
| fuzz | the version 1, compact and T1 decoders, the verifier on mutants, the NPW1 parser and the device API (NSK1), a minute each from committed seeds (`fuzz/corpus`) |
| timing | no branch on a secret in the compiled prover paths ([09-constant-time.md](09-constant-time.md) 9.6), and the same run failing on a planted branch |
| on-chain verifier | the `--check` of every generator; the EVM tests, the code-hash pins of the entry included |
| lean | every theorem builds complete, decided by the kernel, with no new axiom |
| T2 | every T2 generator `--check`; the T2 pin re-proved at one and four threads; the reference at T2; the T2 EVM tests; 300 forged transactions on anvil; every 64th single-bit forgery of the T2 proof, 8,817, refused (all 564,288 are run by `target/release/redteam_t2 1`) |

`ci/gen_vyper_entry.py --check` compiles the Yul verifier and its parts with solc 0.8.28 under the
settings the tests deploy them with and compares their code hashes with those `t1_entry.vy` (and, at `NONOS_SET=t2`, `t2_entry.vy`) pins:
a byte-for-byte reproduction of every contract the entry admits.
