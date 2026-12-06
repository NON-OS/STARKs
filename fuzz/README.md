# fuzz

cargo-fuzz targets for the decoders and verifiers: `decode8` and `decode8c` (format 8, version 1
and compact), `mutate8` and `mutate_verify` (mutated proofs into the verifiers), `parse_shared`,
`pin` and `pin8`. Each never panics, and whatever it accepts re-encodes to the same bytes.

    cargo +nightly fuzz run decode8 -- -max_total_time=60
