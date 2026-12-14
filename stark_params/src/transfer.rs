// NONOS Operating System (AGPL-3.0-or-later)

//! The transfer sets the verifiers on chain check, as the calculator charges
//! them: challenges in F_p³, 301 constraints of degree 8 on 2^11 rows, two
//! DEEP lines (a bound that also covers T2, whose DEEP coefficients are drawn
//! for each column at each point: one affine space, error ε + 1/|K| ≤ 2ε).

use crate::points::GOLDILOCKS;
use crate::Params;

/// T1: rate 2^-7, 23 queries, every grind 20 bits, final degree 2^6, m = 64.
pub const T1: Params = Params {
    modulus: GOLDILOCKS,
    ext_degree: 3,
    log_domain: 18,
    rate_bits: 7,
    fold_log: 3,
    queries: 23,
    query_grind: 20,
    query_chunks_log: 0,
    commit_grind: 20,
    deep_grind: 20,
    deep_lines: 2,
    log_trace: 11,
    max_degree: 8,
    constraints: 301,
    final_log: 6,
    m: 64,
};

/// T2: rate 2^-9, 27 queries, every grind 24 bits, final degree 2^8, m = 5.
pub const T2: Params = Params {
    log_domain: 20,
    rate_bits: 9,
    queries: 27,
    query_grind: 24,
    commit_grind: 24,
    deep_grind: 24,
    final_log: 8,
    m: 5,
    ..T1
};

/// Both, with the name a table prints.
pub const SETS: [(&str, Params); 2] = [("T1", T1), ("T2", T2)];
