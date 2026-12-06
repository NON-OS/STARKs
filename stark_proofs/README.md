# stark_proofs

> **Format 7, being retired; superseded by [`stark8`](../stark8/README.md) and [`air8`](../air8/README.md); kept unchanged until its last consumer moves** ([the consumer table](../README.md#format-7-and-its-consumers)).

Format 7's circuits and their audits, on `nonos-stark`: notes, keys, join-split, nullifiers,
attestation and activity, the recursion assembly and the settlement batch. `src/bin` holds the
emitters that write the pinned vectors and the measurement tools. Without its default `std`
feature the prove path builds as `no_std` + `alloc`, for an operating system to prove in.

## Build and test

    cargo test --release -p stark_proofs --lib
