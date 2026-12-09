# The prover under a phone profile

Measured 2026-12-09. **This is an emulation, not a phone.** Headless
Chromium runs the wasm prover with the playwright Pixel 7 descriptor
(viewport, user agent, touch) and CDP CPU throttling at 4x. The throttle
slows the cores of this machine; it does not model the cores, caches,
memory bandwidth or thermal limits of a Pixel 7. The figures rank costs and
compare builds; they do not predict a phone to the second.

## Host and inputs

| item | value |
|---|---|
| host | Intel Xeon @ 2.30 GHz, 4 threads, 16 GiB |
| Chromium | 158.0.8127.88 (playwright), user agent Chrome/153.0.8010.12 Mobile, Android 14, Pixel 7 |
| node, rustc | v22.23.5, 1.98.1 |
| wasm, one thread | `--profile wallet`, `+simd128`, sha256 `de8b3e20f0f72effe58deb988c7d675219006d84fff102cc4ab3a79042ca85ba` |
| wasm, threaded | `js/build-threads.sh`, sha256 `1546adaa714ab6b5039edfdef98629356fefb30e5cbd8efb16e279ca857ceacf` |
| t1 | `np_prove_example`, the pinned statement of `spec/t1` |
| user | `np_prove_witness`, the user transfer of `spec/t1-user`: the pool transfer, same AIR, set T1 and wire, tree depth 26 |

Every proof in every run equalled its pinned `proof.bin`, byte for byte.

## Commands

    RUSTFLAGS="-C target-feature=+simd128" cargo build --profile wallet -p nox_prove_wasm --target wasm32-unknown-unknown
    node nox_prove_wasm/js/phone.mjs target/wasm32-unknown-unknown/wallet/nox_prove_wasm.wasm 5 4
    node nox_prove_wasm/js/phone.mjs target/wasm32-unknown-unknown/wallet/nox_prove_wasm.wasm 5 1
    cargo run --release -p nox_prove_wasm --example native_time -- 5
    NONOS_PROVER_THREADS=1 cargo run --release -p nox_prove_wasm --features threads --example native_time -- 5
    cargo run --release -p nox_prove_wasm --features threads --example native_time -- 5
    bash nox_prove_wasm/js/build-threads.sh
    node nox_prove_wasm/js/bench-threads.mjs target/wasm32-unknown-unknown/wallet/nox_prove_wasm.wasm 5 1 2 4

`phone.mjs` proves each case in a fresh page per run, so the wasm memory
after a proof is the peak of that run (wasm memory only grows).

## Results, five runs each (seconds)

| run | t1 min | t1 median | t1 max | user min | user median | user max |
|---|---:|---:|---:|---:|---:|---:|
| wasm, Pixel 7 emulation, 4x throttle, one thread | 23.25 | 24.26 | 24.99 | 20.27 | 22.00 | 23.95 |
| wasm, Pixel 7 emulation, no throttle, one thread | 5.70 | 6.52 | 6.77 | 4.48 | 4.79 | 5.61 |
| native, no std (scalar, the wasm code path) | 4.29 | 4.77 | 5.54 | 3.41 | 3.66 | 4.48 |
| native, std (AVX2), one thread | 1.33 | 1.41 | 1.59 | 1.05 | 1.27 | 1.31 |
| native, std (AVX2), four threads | 0.47 | 0.49 | 0.50 | 0.42 | 0.46 | 0.52 |

Threaded wasm, t1, no throttle (`bench-threads.mjs`, median of five):
5.84 s at one thread, 3.51 s at two, 2.76 s at four.

Peak wasm memory: 204.4 MiB for both proofs, at every throttle.

Main thread: the module call is synchronous. Called on the main thread, the
page is blocked for the whole proof (longest 16 ms heartbeat gap 25.0 s for
t1 and 24.0 s for user at 4x). Run in a Worker, the longest gap was 85 ms
(t1) and 80 ms (user). CDP throttling does not reach a Worker (t1 took
6.02 s there at 4x), so Worker times are not phone figures; they show only
that a Worker keeps the page responsive.

## Hot functions, wasm at 4x (self time, CDP sampling profile)

| t1 | user | function |
|---:|---:|---|
| 43.7% | 34.5% | `stark8::keccak_wasm::rounds_simd128`, the Keccak rounds, two states per register |
| 21.6% | 25.1% | `stark8::ntt::coset_rows`, the low degree extension, scalar butterflies on wasm |
| 7.0% | 7.5% | `__multi3`, the 128-bit multiply of every `Fp` product, a call in wasm |
| 3.6% | 4.2% | `stark8::stark::deep::over_l`, the DEEP quotient over L |
| 3.6% | 4.1% | `<Fp3 as Mul>::mul`, extension products (composition and DEEP) |

The constraint closure of `compose::quotient` follows at 3.2% and 3.6%.

## The two largest wins (proposed, not built)

1. **The threaded build as the page prover.** It exists (`threads`,
   `js/worker.js`) and gives the same bytes at any thread count. Measured
   unthrottled on this host: 2.1x at four threads (5.84 s to 2.76 s); the
   Keccak leaves, the LDE and the quotient are already `par` maps. A Pixel 7
   has eight cores; at the same 2.1x the emulated t1 goes from about 24 s to
   about 11 s, and the prover runs off the main thread. Cost: the page needs
   cross-origin isolation (COOP `same-origin`, COEP `require-corp`) for
   shared memory, and a fallback to one thread where the page has none.
2. **SIMD128 field arithmetic in wasm.** `simd::butterfly` has an AVX2 path
   and no wasm path, and every `Fp` product goes through `__multi3`. A wasm
   butterfly on `i64x2` lanes and a Goldilocks product from 32-bit limb
   products (no 128-bit call) cover `coset_rows`, `__multi3`, `Fp3::mul`,
   `over_l` and the quotient: about 40% of the throttled time. At a 2x speed
   on that share the proof is about 20% faster (t1 about 24 s to 19 s at
   4x); the native AVX2 path is 3.4x the scalar one at one thread (4.77 s to
   1.41 s), so 2x on wasm is a cautious figure. The two wins stack.

Measured after: win 2 does not pay here. Both parts were built and kept
off the tree. Four 32-bit products in place of `__multi3`: t1 median 24.74 s
at 4x (24.26 s before). Adding a SIMD128 butterfly (it equalled the scalar
one on about a million butterflies, and the proofs equalled the pins): t1
median 24.57 s, user 22.39 s: `__multi3` fell from 7.0% to 3.8%, but
`coset_rows` stayed at 24.5%. The 20% above was wrong.

Cache layout of the extension, also measured and kept off the tree (gate:
pins equal and a median gain over five runs at 4x larger than the min to
max spread). Each coset is 2^11 rows of 51 columns, about 835 KB.
Depth-first blocks of 64 KiB rows for the early layers: t1 median 24.45 s
(23.22 to 25.65), user 20.26 s (20.01 to 21.05); native one thread t1
1.265 s against 1.314 s, within the spread. Each column transformed on its
own (16 KB, in L1) and written into the rows once: t1 23.69 s (23.46 to
25.37), user 20.60 s; native slower, 1.547 s, without the AVX2 rows. In
both the extension kept about 22% of the profile, so its cost on wasm is
the 64-bit arithmetic itself, not the memory it walks; the reading of
"memory, not arithmetic" in an earlier version of this note was wrong. A real ARM phone lowers the 64-bit lanes differently and was not
measured. Win 1 stands.

Not proposed: Keccak is the largest single cost and already runs two
states per register; less of it means fewer hashes, which is a protocol
change, not a prover one.
