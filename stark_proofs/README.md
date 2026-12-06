# stark_proofs

Format 7's circuits and their audits, on `nonos-stark`: notes, keys, join-split, nullifiers,
attestation and activity, the recursion assembly and the settlement batch. `src/bin` holds the
emitters that write the pinned vectors and the measurement tools. Without its default `std`
feature the prove path builds as `no_std` + `alloc`, for an operating system to prove in.

Format 7 is being retired in favour of format 8 (`air8`); this crate is kept for its existing
consumers.

## Build and test

    cargo test --release -p stark_proofs --lib
