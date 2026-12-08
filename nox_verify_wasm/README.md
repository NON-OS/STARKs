# nox_verify_wasm

`nox_verify` as a WebAssembly module a page instantiates with `WebAssembly.instantiate` alone: no
bindings generator, no imports. The exports and their codes are listed in `src/lib.rs`;
`js/check.mjs` runs the pinned vectors through the module in Node.

The T1 transfer (`spec/t1`, 80 words), the proof the on-chain verifiers take, has its own
export, `nv_verify_t1` (`src/t1.rs`), with the AIR and the format 8 verifier they are generated
against; `js/nox-verify.mjs` calls it as `verifyT1(proof, words)`.

    cargo build --profile wallet -p nox_verify_wasm --target wasm32-unknown-unknown
    node nox_verify_wasm/js/check.mjs target/wasm32-unknown-unknown/wallet/nox_verify_wasm.wasm spec

## The module against the native verifier

At STARKs `2448b03` the module built by the command above has SHA-256
`069705aae4f1ae764b2b4b25c885d51f4088530b17ddaa5d39c63fb7edbcdf06`, the same bytes the web page
of the wallet loads. Run on Node v22.23.5 against `t1_verify_dir`, the native verifier:

| cases | native | wasm |
|---|---|---|
| the `decode_t1` fuzz corpus, 192 inputs, each as a proof and spliced into the pinned proof, and the pinned proof: 385 | 2 accepted, 383 refused | the same verdict on every case |
| every single-bit flip of `spec/t1/proof.bin`: 417,808 | 0 accepted (CI red team) | 0 accepted, the pinned proof accepted first |

The two accepted corpus cases are the pinned proof byte for byte: one corpus input is 4 bytes
long, so its splice changes nothing. Commands, from the repository root:

    cargo build --release -p t1lab --bin t1_verify_dir
    python3 ci/corpus_cases.py /tmp/cases
    target/release/t1_verify_dir /tmp/cases | sort > native.txt
    node nox_verify_wasm/js/verify_dir.mjs target/wasm32-unknown-unknown/wallet/nox_verify_wasm.wasm /tmp/cases | sort > wasm.txt
    diff native.txt wasm.txt
    node nox_verify_wasm/js/flips.mjs "$PWD/nox_verify_wasm/js/nox-verify.mjs" \
      target/wasm32-unknown-unknown/wallet/nox_verify_wasm.wasm spec/t1/proof.bin spec/t1/words.json 4

`ci/cross_verify.py` runs the pinned proof and its forgeries through the native verifier, this
module, the Vyper verifier and the Yul verifier in CI, and fails unless all four agree.
