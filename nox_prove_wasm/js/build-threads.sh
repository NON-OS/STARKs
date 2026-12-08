#!/usr/bin/env bash
# The threaded T1 prover module with SIMD128: std rebuilt with wasm atomics, one shared
# memory the page creates and every worker imports, and the hooks a worker
# needs before it runs (its stack pointer and thread-local block).
#
#   bash nox_prove_wasm/js/build-threads.sh
#
# Writes target/wasm32-unknown-unknown/wallet/nox_prove_wasm.wasm.
set -euo pipefail
cd "$(dirname "$0")/../.."
RUSTFLAGS="-C target-feature=+atomics,+bulk-memory,+mutable-globals,+simd128 \
 -C link-arg=--shared-memory -C link-arg=--import-memory \
 -C link-arg=--max-memory=2147483648 \
 -C link-arg=--export=__stack_pointer -C link-arg=--export=__wasm_init_tls \
 -C link-arg=--export=__tls_size -C link-arg=--export=__tls_align" \
cargo +nightly-2026-01-16 build --profile wallet -p nox_prove_wasm --features threads \
  --target wasm32-unknown-unknown -Zbuild-std=std,panic_abort
