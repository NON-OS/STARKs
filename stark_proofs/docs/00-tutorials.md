# Tutorials

Building, verifying, proving and reproducing, step by step.


You need Rust (the toolchain is pinned in `rust-toolchain.toml`), Python 3, and for the browser
module Node 22. The Zig client needs Zig 0.14.0. The Lean core needs [elan](https://github.com/leanprover/elan).

The builds:

| feature | what it builds |
|---|---|
| `parallel` | uses every core (rayon); add it to every build below except wasm |
| `fri8` | the deployed transcript: radix 8, 32-byte digests, exact draws, the DEEP grind, format 7 |
| `not_before` | the 37-word transfer (implies `fri8`) |
| `claim` | the 38-word claim (implies `fri8`) |

## 1. Build and run the suites

```sh
cargo build --release --workspace --features parallel

cargo test --release -p nonos-stark --features parallel
cargo test --release -p stark_proofs --features "parallel fri8" --lib
cargo test --release -p stark_proofs --features "parallel not_before" --lib
cargo test --release -p stark_proofs --features "parallel claim" --lib
```

Each circuit's suite proves honest statements, refuses tampered ones with the circuit alone, and
audits every cell of a satisfying witness: a cell no constraint reads must be named by a rule, and
the counts are pinned.

## 2. Verify a pinned proof

```sh
cargo test --release -p nox_verify
```

This verifies every proof under `spec/` through its statement's compiled program image, and checks
that each is refused with a public word moved or a byte flipped. `nox_verify` is `no_std` and is
what a gate links:

```rust
use nox_verify::{statements::NOT_BEFORE, verify};

let proof: &[u8] = /* format 7 bytes */;
let words: &[u64] = /* the statement's public words */;
verify(&NOT_BEFORE, proof, words)?; // Ok(()) or a Refusal saying why
```

## 3. Verify in a browser

```sh
rustup target add wasm32-unknown-unknown
cargo build --profile wallet -p nox_verify_wasm --target wasm32-unknown-unknown
node nox_verify_wasm/js/check.mjs target/wasm32-unknown-unknown/wallet/nox_verify_wasm.wasm spec
```

`nox_verify_wasm/js/nox-verify.mjs` is the page's interface (`load`, `verify`, `attestWords`,
`leaf`, `foldTree`, `blake3`). Public words go in as `BigInt`: a JSON number keeps 53 bits and a
word runs to 64, so read them with `wordsFromJson`.

## 4. Prove a payment the way a wallet does

```sh
cargo run --release -p nox_prover --features "parallel not_before" --bin nox_bench -- \
  spec/wallet-vectors-not-before/transfer-eth/request.json \
  spec/wallet-vectors-not-before/transfer-eth/seed.json proof.json
```

The request and seed formats are in [nox_prover/REQUEST.md](../../nox_prover/REQUEST.md). Apps link the
same code through the C interface in `nox_prover/include/nox_prover.h`: `nox_prove_ex` reports
progress phase by phase and can be cancelled, and `nox_activity_prove` proves a weekly activity
claim. The vectors under `spec/wallet-vectors-*` are what a wallet build must reproduce byte for
byte from fixed entropy.

## 5. Reproduce a release build

```sh
git archive <commit> | tar -x -C src && cd src
RUSTFLAGS="--remap-path-prefix=$PWD=/src --remap-path-prefix=$HOME/.cargo=/cargo --remap-path-prefix=$HOME/.rustup=/rustup" \
  cargo build --profile wallet -p nox_verify_wasm --target wasm32-unknown-unknown
sha256sum target/wasm32-unknown-unknown/wallet/nox_verify_wasm.wasm
```

Built twice from two directories, the module and the prover libraries come out identical.

## 6. Re-derive a program image

The image a verifier pins is compiled from the circuit, never typed. `emit_activity` (and each
statement's emitter) writes a proof's per-query encoding, `proof.f5`, beside `proof.bin`; the
oracle and the tape are read from it:

```sh
cargo run --release -p stark_proofs --features "parallel fri8" --bin emit_activity -- out
cargo run --release -p stark_proofs --features "parallel fri8" --bin emit_program_oracle -- \
  out/k1/proof.f5 oracle.json activity q=19 grind=28 extra=5
cargo run --release -p stark_proofs --features "parallel fri8" --bin emit_transition_tape -- \
  transition-tape.json activity=out/k1/proof.f5.publics.json oracle.json
```

The tape is accepted only if replaying it reproduces every transition the oracle recorded. The
contracts repository encodes it into the program and image whose hashes are in the tables above.

## 7. Run the Zig client

```sh
cd ocean && zig build test --summary all
```

Zig 0.14.0. The client rebuilds every pinned wallet vector from its own keys, trees, nullifiers
and commitments and must land on the words the Rust prover proved; the activity test folds the
week's leaves to its root and derives T and K. `python3 ci/vector_agree.py --root .` checks that
the client and the circuit still agree on the key hierarchy and the intent's layout.

## 8. Check the Lean core

```sh
cd lean && lake build
```

No Mathlib, no admitted proof, no axiom beyond Lean's own. Tests in `stark_proofs` read the models'
constants and tables out of the `.lean` files and hold them equal to the circuits, so neither side
can move alone.
