# nox_verify_wasm

`nox_verify` as a WebAssembly module a page instantiates with `WebAssembly.instantiate` alone: no
bindings generator, no imports. The exports and their codes are listed in `src/lib.rs`;
`js/check.mjs` runs the pinned vectors through the module in Node.

    cargo build --profile wallet -p nox_verify_wasm --target wasm32-unknown-unknown
    node nox_verify_wasm/js/check.mjs target/wasm32-unknown-unknown/wallet/nox_verify_wasm.wasm spec
