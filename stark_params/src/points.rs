// NONOS Operating System (AGPL-3.0-or-later)

//! Named parameter sets: the deployed format 7 points, held to their
//! published figures by `tests/published.rs`, and the binding targets.

use crate::Params;

/// Goldilocks, 2^64 - 2^32 + 1.
pub const GOLDILOCKS: u64 = 0xFFFF_FFFF_0000_0001;

/// The format 7 shape every deployed point shares: challenges in F_p², a 2^23
/// domain at rate 2^-6, radix-8 folds after 21 bits, the DEEP round after 19,
/// m = 3. The composition round is charged at most 256 constraints.
const FORMAT7: Params = Params {
    modulus: GOLDILOCKS,
    ext_degree: 2,
    log_domain: 23,
    rate_bits: 6,
    fold_log: 3,
    queries: 19,
    query_grind: 28,
    query_chunks_log: 3,
    commit_grind: 21,
    deep_grind: 19,
    deep_lines: 1,
    log_trace: 13,
    max_degree: 11,
    constraints: 256,
    final_log: 8,
    m: 3,
};

/// Point A, the wallet's default: 19 queries after 28 bits.
pub const A: Params = FORMAT7;
/// Point A′: 18 queries after 31 bits.
pub const A_PRIME: Params = Params {
    queries: 18,
    query_grind: 31,
    ..FORMAT7
};
/// Point B: 17 queries after 33 bits.
pub const B: Params = Params {
    queries: 17,
    query_grind: 33,
    ..FORMAT7
};
/// The attestation point: 26 queries after 28 bits, a 2^14 trace of degree 8.
pub const ATTEST: Params = Params {
    queries: 26,
    log_trace: 14,
    max_degree: 8,
    ..FORMAT7
};

/// Every named point, with the name a table prints.
pub const NAMED: [(&str, Params); 4] =
    [("A", A), ("A'", A_PRIME), ("B", B), ("attestation", ATTEST)];

/// The floor every use must clear: provable bits.
pub const PROVABLE_FLOOR: f64 = 100.0;
/// A sanity margin on the capacity heuristic, kept so no set is weaker than
/// before; it is not a security level (the heuristic's conjecture is
/// disproved, ePrint 2025/2046, 2026/782).
pub const CONJECTURED_FLOOR: f64 = 128.0;

/// Whether a set clears the floor, the summed error (Johnson radius, BCIKS20)
/// at 100 bits or more, and the capacity heuristic's margin at 128.
pub fn meets_targets(p: &Params) -> bool {
    let r = crate::Report::of(p);
    r.total >= PROVABLE_FLOOR && r.conjectured >= CONJECTURED_FLOOR
}

/// Format 8 at its largest admitted instance (`spec/format8/params.txt`):
/// challenges in F_p³, rate 2^-3, 54 queries, every grind 20 bits, a final
/// layer of degree below 8, and the caps the verifier enforces: a 2^22
/// domain, 2^19 rows, degree 16, 1024 constraints with boundaries. Every
/// smaller instance has every round at least as strong
/// (`tests/format8.rs`).
pub const FORMAT8: Params = Params {
    modulus: GOLDILOCKS,
    ext_degree: 3,
    log_domain: 22,
    rate_bits: 3,
    fold_log: 3,
    queries: 54,
    query_grind: 20,
    query_chunks_log: 0,
    commit_grind: 20,
    deep_grind: 20,
    deep_lines: 2,
    log_trace: 19,
    max_degree: 16,
    constraints: 1024,
    final_log: 3,
    m: 64,
};

/// The on-chain measurement set at the attestation's size: rate 2^-12, 13
/// queries after 28 bits, 20-bit fold and DEEP grinds, a 2^9-row trace of
/// degree 9 on a 2^21 domain (air8/src/bin/emit_evm8.rs).
pub const EVM8_ATTEST: Params = Params {
    modulus: GOLDILOCKS,
    ext_degree: 3,
    log_domain: 21,
    rate_bits: 12,
    fold_log: 3,
    queries: 13,
    query_grind: 28,
    query_chunks_log: 0,
    commit_grind: 20,
    deep_grind: 20,
    deep_lines: 2,
    log_trace: 9,
    max_degree: 9,
    constraints: 22,
    final_log: 3,
    m: 64,
};
