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
