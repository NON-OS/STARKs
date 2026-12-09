# 8. Reproducibility

Every pinned proof is written by an emitter from fixed entropy, deterministically, and its bytes do
not depend on the thread count. Every generated contract is its generator's output. CI rebuilds
and compares all of them; each command below runs from the repository root.

## 8.1 Pins

| pin | bytes | keccak256 | written by |
|---|---:|---|---|
| `spec/t1/proof.bin`, the transfer at T1, tree depth 26 | 51,626 | `3206d96955764e3882da27d5cc33db7abec4ab84a3281f5b75672ab95e38ce03` | `emit_t1_transfer` of `t1lab` |
| `spec/transfer8/proof.bin`, the transfer at the format 8 set | 170,653 | `84a25567f3ed27aa77fca0253d1ae2c1e0e1d0fb6dd3d457f7f8958807af32eb` | `emit_transfer8` of `air8` |
| `spec/attest8/kernel/proof.bin` | 112,677 | `1117ae613050dacc1fca2bdb10363d5fa170c8a511c059a085d8a317f0060319` | `air8`'s `emit_attest8` |
| `spec/attest8/capsule/proof.bin` | 112,677 | `6321c437113e3ce383e00b62a617be37d9060f33794b816e5f55e3645a487d86` | the same |
| `spec/attest8/bootloader/proof.bin` | 112,677 | `d8d05c4292ef3cc9c41e55b65f65c2c17cee53573a633cc32a7af8e85f992279` | the same |

Beside each proof: its words (`words.json`), every challenge its transcript draws (`kat.txt`) and
a manifest with its set and hash. `spec/t1/shape.txt` holds the T1 set and every count its
encoding and statement depend on. Known answers for the hashes: `spec/poseidon2/vectors.json`
(permutation, compression, the empty tree at every height) and `spec/shield/vectors.json` (notes:
nk, pk, owner tag, commitment, nullifier).

## 8.2 Commands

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

    # every generated contract is its generator's output
    for g in ci/gen_vyper_*.py ci/gen_yul_*.py; do python3 $g --check; done

    # the verifiers on a local EVM
    pip install -r evm/requirements.txt && (cd evm/tests && python -m pytest -q)

    # the soundness theorems
    (cd lean && lake build)

    # the format 8 binaries, built clean twice from two trees, identical
    python3 ci/reproduce8.py

## 8.3 What CI holds

| job | checks |
|---|---|
| hygiene | each quantity has one home (`ci/one_home.py`); the clients' vectors agree (`ci/vector_agree.py`); the documentation standard (`ci/docs_standard.py`) |
| format 8 engine | `stark8` and `air8` tests, the format 8 pins and hash vectors re-emitted and compared among them; `stark8` built for a target without `std` |
| soundness calculator | `stark_params` tests: every admitted instance clears 100 summed bits |
| reference verifier, differential | every `ref/` check above; the T1 pin at one and four threads |
| format 8 builds | `ci/reproduce8.py`: identical binaries, each clean build within its limit |
| fuzz | the version 1, compact and T1 decoders, the verifier on mutants, the NPW1 parser and the device API (NSK1), a minute each from committed seeds (`fuzz/corpus`) |
| timing | no branch on a secret in the compiled prover paths ([09-constant-time.md](09-constant-time.md) 9.6), and the same run failing on a planted branch |
| on-chain verifier | every generator's `--check`; the EVM tests, the entry's code-hash pins included |
| lean | every theorem builds complete, decided by the kernel, with no new axiom |

`ci/gen_vyper_entry.py --check` compiles the Yul verifier and its parts with solc 0.8.28 under the
settings the tests deploy them with and compares their code hashes with those `t1_entry.vy` pins:
a byte-for-byte reproduction of every contract the entry admits.
