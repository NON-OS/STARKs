#!/usr/bin/env bash
# NONOS Operating System (AGPL-3.0-or-later)
# The local gate: the Lean proofs, their axioms, the Lean to Rust bindings,
# the prover wipe scan, a slice of the verifier fuzz, the T1 and T2 generators,
# the T2 pin, reference, chain verifier and red team, the line ratchet and the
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
echo "check: AIR exported to Lean"
# lean/Shield/Air/Generated.lean is the transfer AIR as data, emitted from
# air8. Regenerate it and diff, so a change to the circuit that Lean does not
# see breaks here, as the set bindings above do.
cargo build -q --release -p t1lab --bin emit_lean_air
gen=$(mktemp)
target/release/emit_lean_air "$gen"
diff lean/Shield/Air/Generated.lean "$gen"
rm -f "$gen"
echo "check: wipe scan"
cargo test -q --release -p stark8 --test wipe_scan
echo "check: verifier fuzz slice"
# 1,018 cases at a fixed seed through the shipped verifiers: Rust, the chain
# entry (titanoboa, evm/requirements.txt) and the nox_verify_wasm module.
# NONOS_EVM_PYTHON names a Python with titanoboa; python3 by default.
cargo build -q --release -p t1lab --bin t1_verify_dir --bin emit_margins
cargo build -q --profile wallet -p nox_verify_wasm --target wasm32-unknown-unknown
# ct_probe is its own crate: build it, so a change in the engine types breaks here first.
(cd ct_probe && cargo build -q --release)
margins=target/verifier-fuzz-margins
[ -f "$margins/user_m9/proof.bin" ] || target/release/emit_margins "$margins"
"${NONOS_EVM_PYTHON:-python3}" ci/verifier_fuzz.py target/release/t1_verify_dir "$margins" \
  --count 500 --batch 500 --jobs 2 --seed check \
  --wasm target/wasm32-unknown-unknown/wallet/nox_verify_wasm.wasm \
  --findings target/verifier-fuzz-findings | tail -1
echo "check: generators, T1 and T2"
# Every generator rewrites nothing: evm/src and evm/vyper are its output at
# each set. gen_yul_last is T2 only (a last layer above 64 coefficients); the
# Vyper divisors, queries and sort are T1 only (no T2 Vyper reference).
py="${NONOS_EVM_PYTHON:-python3}"
for g in ci/gen_*.py; do
  n=$(basename "$g")
  [ "$n" = gen_yul_last.py ] || NONOS_SET=t1 "$py" "$g" --check
  case "$n" in gen_vyper_divisors.py|gen_vyper_queries.py|gen_vyper_sort.py) ;; *) NONOS_SET=t2 "$py" "$g" --check ;; esac
done
echo "check: T2 pin, reference, chain verifier, red team"
cargo build -q --release -p t1lab --bin emit_t2_transfer --bin redteam_t2
t2=target/check-t2
rm -rf "$t2"
NONOS_PROVER_THREADS=4 target/release/emit_t2_transfer "$t2" >/dev/null
diff -r spec/t2 "$t2"
# One note spent twice, proved with the nullifier check left out (feature
# forge): the vector the verifiers must refuse, rebuilt byte for byte.
cargo build -q --release -p t1lab --features forge --bin emit_t2_same_note
same=target/check-t2-same-note
rm -rf "$same"
NONOS_PROVER_THREADS=4 target/release/emit_t2_same_note "$same" >/dev/null
diff -r spec/t2-same-note "$same"
NONOS_SET=t2 python3 ref/t1.py | tail -1
(cd evm/tests && NONOS_SET=t2 "$py" -m pytest -q -p no:cacheprovider test_t1_yul_verifier.py test_gas_opcode.py | tail -1)
# Every 64th bit of the pinned T2 proof flipped alone: 8,817 forgeries, each refused.
target/release/redteam_t2 64 | tail -1
echo "check: line ratchet"
python3 ci/line_ratchet.py
echo "check: documentation standard"
python3 ci/docs_standard.py
echo "check: ok"
