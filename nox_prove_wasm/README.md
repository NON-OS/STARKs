# nox_prove_wasm

The format 8 T1 transfer prover, built for a web page. The module exports
plain functions over its own memory, so a page loads it with
`WebAssembly.instantiate` and needs no bindings toolchain.

| export | does |
|---|---|
| `np_alloc(len)` | `len` bytes of module memory, aligned to 8 |
| `np_free(ptr, len)` | frees what `np_alloc` returned |
| `np_prove_example(out, cap)` | proves the pinned statement of `spec/t1`; writes the proof if it fits in `cap` and returns its length, 0 if refused |
| `np_prove_witness(npw, len, entropy, elen, out, cap)` | proves a user transfer from its NPW1 bytes (`air8/src/shield/input.rs`) with ZK salts from `elen` (16 to 64) bytes of entropy the page draws; returns the proof length or minus the refusal code (1 format, 2 or 3 a path or key, 4 the insert root, 5 or 6 a spent note, 7 or 8 a position, 9 values, 11 a public word out of range, 10 the prover, 12 stopped by `env.np_phase`); the NPW1 bytes and the entropy are zeroed in every case |
| `np_keccak_check(rounds)` | 1 if the batched keccak-f equals the scalar one |

The module imports one function, `env.np_phase(phase)`: it is called as
each of the six phases of the prover ends (trace, compose, commit, deep,
FRI, queries, numbered 1 to 6) with that number and nothing else, and a
return of 0 stops the proof, refused with 12 after every prover buffer is
cleared. A loader that wants no progress passes `() => 1`.

The pinned statement is the example transfer of `air8::shield::fixture`, proved
at the T1 set from the entropy `t1 transfer`, as `t1lab` writes `spec/t1`. The
proof must equal `spec/t1/proof.bin` byte for byte:

    cargo test --release -p nox_prove_wasm
    RUSTFLAGS="-C target-feature=+simd128" \
        cargo build --profile wallet -p nox_prove_wasm --target wasm32-unknown-unknown
    node nox_prove_wasm/js/check.mjs target/wasm32-unknown-unknown/wallet/nox_prove_wasm.wasm
    node nox_prove_wasm/js/bench.mjs target/wasm32-unknown-unknown/wallet/nox_prove_wasm.wasm 10

`bench.mjs` runs the module in Chromium (the playwright package) and prints the
time of each prove; nothing leaves the machine. This build runs on one thread.
It is the module of a page without cross-origin isolation, so it is built with
SIMD128. In headless Chromium 158 on a 4-core x86_64 host, four rounds of five
proves each, the median prove took 4.89, 5.01, 5.04 and 5.71 s with SIMD128 and
5.76, 5.80, 5.99 and 6.43 s without it, every proof equal to `spec/t1/proof.bin`.
Every browser engine in current use runs SIMD128.

The entropy of `np_prove_witness` must come from `crypto.getRandomValues`, fresh for
each proof: the salts that hide the witness are drawn from it, so the proof hides the
witness only if the entropy is secret and never reused. The fixed entropy of
`spec/t1-user` is for the golden vectors alone.

A user transfer is refused before any proving when its paths or key do not rebuild the
roots it names, its insert path does not rebuild the root before, it spends a nullifier
named spent, a position passes 8n + 3, or its values do not balance
(`air8/src/shield/check.rs`). The parsed witness is wiped after proving and nothing is
logged. `spec/t1-user` holds the golden vectors: a user witness, its proof and one
invalid witness per refusal; `js/check.mjs` runs them all through the module.

## SIMD128

Built with `RUSTFLAGS="-C target-feature=+simd128"`, stark8 batches keccak-f
two states to a register (`stark8/src/keccak_wasm.rs`); `np_keccak_check`
compares it with the scalar keccak-f inside the module, and `js/check.mjs`
runs that check before it proves. The one-thread build above and the threaded
build both have it.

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

## The page prover

A page proves through `js/prover.js`: the module runs in one dedicated
Worker (`js/prover-worker.js`), on one thread, with no shared memory, so the
page needs no cross-origin isolation and its own thread stays free for the
whole proof. The page sees the stages loading, ready, proving, phase (with
the percent done: 29, 35, 53, 72, 99, 100 as the six phases end, their
measured shares of the wall time), then done, refused (with the code above)
or cancelled. `cancel()` rejects the proof at once. On an isolated page it
also sets a shared flag the Worker reads as each phase ends: the prover
stops there with every buffer cleared (stage cleared) and the Worker stays;
if that takes longer than `grace` ms (10,700 by default, 1.5 times the
longest phase at the 4x phone emulation) the Worker is terminated (stage
terminated). Without isolation it is terminated at once, and the browser
frees its memory with no wipe. A new proof waits until the old one is
cleared or its Worker gone, so two prover heaps never coexist. Without entropy from the
page, the Worker draws 32 bytes from `crypto.getRandomValues` itself.

Given the threaded build too (`{ threaded, helper: "worker.js" }`), the
Prover runs it only where the page is cross-origin isolated and has
`SharedArrayBuffer`: the prover Worker makes the shared memory and starts
its helpers, so `cancel()` ends them all. Anywhere else it runs the one
thread build. Isolation needs, on the page and on every worker script:

    Cross-Origin-Opener-Policy: same-origin
    Cross-Origin-Embedder-Policy: require-corp

    node nox_prove_wasm/js/worker-check.mjs <one thread .wasm> [threaded .wasm]

checks it in Chromium under the Pixel 7 emulation at a 4x throttle, without
the headers (the one thread build must run) and with them (the threaded
one must): the pinned bytes, the stages, every refusal code, no stall of
the page thread of 200 ms or more, and a cancel followed by a proof equal
to the pin.

## Phone profile

`js/phone.mjs` runs both proofs under a Pixel 7 emulation with a CPU
throttle, and `examples/native_time.rs` runs them natively for reference;
`PHONE.md` holds the figures, the commands and the hot functions.
