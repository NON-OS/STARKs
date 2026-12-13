# stark_params

The soundness calculator. For a parameter set it states the bits of each round (composition, out of
domain, DEEP, each FRI fold, the query phase) under the Johnson-radius proximity gaps of BCIKS20,
their sum, and the capacity heuristic, which is printed for comparison and is not a security
level (its conjecture is disproved, ePrint 2025/2046, 2026/782). Grinds are credited at what a
re-drawing prover pays: a chained grind at its last piece (`query_chunks_log`), and the DEEP round
charges as many lines as its batch has (`deep_lines`).

`src/points.rs` holds the named points: A, A', B of format 7 and the attestation, format 8 at its
caps, and the on-chain measurement set. `tests/published.rs` holds them to the figures the docs
publish; `lean/Shield/T1.lean` and `T2.lean` decide those of T1 and T2.

    cargo run -p stark_params --bin soundness
    cargo test -p stark_params
