#!/usr/bin/env bash
# NONOS Operating System (AGPL-3.0-or-later)
# The local gate: the Lean proofs, their axioms, the Lean to Rust bindings,
# the prover wipe scan, a slice of the verifier fuzz, the line ratchet and the
# documentation standard. The pre-push hook
# (.githooks/pre-push) runs it; any failure stops the push.
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
export PATH="$HOME/.elan/bin:$PATH"

echo "check: lake build"
(cd lean && lake build >/dev/null)
echo "check: nothing admitted"
if grep -rnE "^[^-]*\b(sorry|native_decide)\b|^axiom " lean --include='*.lean' --exclude-dir=.lake; then
  echo "check: an admitted step" >&2
  exit 1
fi
echo "check: axioms"
(cd lean && lake env lean Shield/Audit.lean) | python3 ci/check_axioms.py
echo "check: Lean to Rust bindings"
cargo test -q --release -p t1lab --test lean_set --test lean_lemma_u
echo "check: wipe scan"
cargo test -q --release -p stark8 --test wipe_scan
echo "check: verifier fuzz slice"
# 1,018 cases at a fixed seed through the shipped verifiers: Rust, the chain
# entry (titanoboa, evm/requirements.txt) and the nox_verify_wasm module.
# NONOS_EVM_PYTHON names a Python with titanoboa; python3 by default.
cargo build -q --release -p t1lab --bin t1_verify_dir --bin emit_margins
cargo build -q --profile wallet -p nox_verify_wasm --target wasm32-unknown-unknown
margins=target/verifier-fuzz-margins
[ -f "$margins/user_m9/proof.bin" ] || target/release/emit_margins "$margins"
"${NONOS_EVM_PYTHON:-python3}" ci/verifier_fuzz.py target/release/t1_verify_dir "$margins" \
  --count 500 --batch 500 --jobs 2 --seed check \
  --wasm target/wasm32-unknown-unknown/wallet/nox_verify_wasm.wasm \
  --findings target/verifier-fuzz-findings | tail -1
echo "check: line ratchet"
python3 ci/line_ratchet.py
echo "check: documentation standard"
python3 ci/docs_standard.py
echo "check: ok"
