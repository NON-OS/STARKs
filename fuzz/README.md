# fuzz

cargo-fuzz targets for the decoders and verifiers: `decode8` and `decode8c` (format 8, version 1
and compact), `mutate8` and `mutate_verify` (mutated proofs into the verifiers), `parse_shared`,
`pin` and `pin8`; `npw1` (the NPW1 parser: whatever it accepts writes back to the same bytes, and
whatever it refuses leaves the witness it was filling wiped), `nsk1` (the shield device API: every
response is NSK1 with a status it names, the request zeroed, only the golden proof verified) and
`decode_t1` (the T1 transfer proof decoder: one encoding per proof, only the pinned proof
verifies). Each never panics, and whatever it accepts re-encodes to the same bytes.

    cargo +nightly fuzz run decode8 -- -max_total_time=60

`nsk1` fuzzes op 4 with the test prover of `shield_kit` (feature `test_prover`), which builds only
with debug assertions: run the targets without `-O`, as `cargo fuzz` does by default.
