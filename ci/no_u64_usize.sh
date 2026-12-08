#!/usr/bin/env bash
# NONOS Operating System (AGPL-3.0-or-later)
# No `u64 as usize` (or i64 as usize) in the crates that decode what a
# prover or a page hands in: air8, shield_kit, nox_verify, stark8. On
# wasm32 a usize is 32 bits, so such a cast keeps the low half and one
# input reads two ways (2^32 + k as k). Only usize::try_from is allowed.
# Clippy names the types, so a u8, u16 or u32 cast, which loses nothing,
# is not reported.
set -euo pipefail
out=$(cargo clippy --release -p air8 -p shield_kit -p nox_verify -p stark8 --lib --bins \
  -- -W clippy::cast_possible_truncation 2>&1 || true)
hits=$(printf '%s\n' "$out" | grep -A1 -E 'casting `(u64|i64)` to `(usize|isize)`' \
  | grep -E '^\s+--> (air8|shield_kit|nox_verify|stark8)/' || true)
if [ -n "$hits" ]; then
  echo "no_u64_usize: a 64-bit value cast to usize in a decoder crate; use usize::try_from:" >&2
  printf '%s\n' "$hits" >&2
  exit 1
fi
echo "no_u64_usize: ok"
