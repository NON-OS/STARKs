#!/usr/bin/env bash
# NONOS Operating System (AGPL-3.0-or-later)
# The local gate: the Lean proofs, their axioms, the Lean to Rust bindings,
# the prover wipe scan and the documentation standard. The pre-push hook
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
echo "check: documentation standard"
python3 ci/docs_standard.py
echo "check: ok"
