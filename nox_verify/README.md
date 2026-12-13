# nox_verify

Verify-only and `no_std`: a boot or spawn gate checks a proof against a pinned circuit image (its
keccak256), the parameter ids it accepts and the periodic root, nothing else. Format 7 is the
format of the gate today; `format8.rs` checks format 8 attestation and
transfer proofs beside it.

`src/bin/verify8_cases.rs` runs the differential corpus against the Python reference
(`ref/differential.py`).

    cargo test --release -p nox_verify
    cargo build --release -p nox_verify --bin verify8_cases && python3 ref/differential.py target/release/verify8_cases 96
