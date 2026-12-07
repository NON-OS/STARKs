# nox_verify_wasm

`nox_verify` as a WebAssembly module a page instantiates with `WebAssembly.instantiate` alone: no
bindings generator, no imports. The exports and their codes are listed in `src/lib.rs`;
`js/check.mjs` runs the pinned vectors through the module in Node.

The T1 transfer (`spec/t1`, 80 words), the proof the on-chain verifiers take, has its own
export, `nv_verify_t1` (`src/t1.rs`), with the AIR and the format 8 verifier they are generated
against; `js/nox-verify.mjs` calls it as `verifyT1(proof, words)`.

    cargo build --profile wallet -p nox_verify_wasm --target wasm32-unknown-unknown
    node nox_verify_wasm/js/check.mjs target/wasm32-unknown-unknown/wallet/nox_verify_wasm.wasm spec
