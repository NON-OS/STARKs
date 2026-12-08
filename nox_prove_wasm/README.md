# nox_prove_wasm

The format 8 T1 transfer prover, built for a web page. The module exports
plain functions over its own memory, so a page loads it with
`WebAssembly.instantiate` and needs no bindings toolchain.

| export | does |
|---|---|
| `np_alloc(len)` | `len` bytes of module memory, aligned to 8 |
| `np_free(ptr, len)` | frees what `np_alloc` returned |
| `np_prove_example(out, cap)` | proves the pinned statement of `spec/t1`; writes the proof if it fits in `cap` and returns its length, 0 if refused |

The pinned statement is the example transfer of `air8::shield::fixture`, proved
at the T1 set from the entropy `t1 transfer`, as `t1lab` writes `spec/t1`. The
proof must equal `spec/t1/proof.bin` byte for byte:

    cargo test --release -p nox_prove_wasm
    cargo build --profile wallet -p nox_prove_wasm --target wasm32-unknown-unknown
    node nox_prove_wasm/js/check.mjs target/wasm32-unknown-unknown/wallet/nox_prove_wasm.wasm
    node nox_prove_wasm/js/bench.mjs target/wasm32-unknown-unknown/wallet/nox_prove_wasm.wasm 10

`bench.mjs` runs the module in Chromium (the playwright package) and prints the
time of each prove; nothing leaves the machine. This build runs on one thread.

## SIMD128

Built with `RUSTFLAGS="-C target-feature=+simd128"`, stark8 batches keccak-f
two states to a register (`stark8/src/keccak_wasm.rs`); `np_keccak_check`
compares it with the scalar keccak-f inside the module, and `js/check.mjs`
runs that check before it proves. The threaded build always has SIMD128.

## Threaded

With the `threads` feature, `src/pool.rs` gives `stark8::par` a pool of Web
Workers that share the module memory: one worker proves and calls
`np_set_pool(threads)`; each other worker calls `np_worker` and takes job
indices. The proof does not depend on the thread count.

    bash nox_prove_wasm/js/build-threads.sh
    node nox_prove_wasm/js/bench-threads.mjs target/wasm32-unknown-unknown/wallet/nox_prove_wasm.wasm 5 1 2 4

The build needs nightly-2026-01-16 with `rust-src`: it rebuilds std
(`-Zbuild-std`) with wasm atomics; the page needs cross-origin isolation (COOP `same-origin`, COEP
`require-corp`), which `bench-threads.mjs` serves from 127.0.0.1. Each helper
worker gets its own stack (1 MiB) and thread-local block, allocated by the
prover worker before the helper first runs (`js/worker.js`).
