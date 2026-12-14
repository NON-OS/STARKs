// NONOS Operating System (AGPL-3.0-or-later)
//! Measurements toward one transfer in one transaction. Nothing here is a
//! pinned format: each lever is proved, encoded and verified by the format 8
//! engine, and its bytes and soundness reported (`t1lab/table.py`).

pub mod fixture;
pub mod lean_air;
pub mod redteam;
pub mod sym;
pub mod whir;

use stark8::air::Air;
use stark8::stark::Params;

/// The calculator's view of `air` under `p`.
pub fn calc_of<A: Air>(air: &A, p: &Params) -> stark_params::Params {
    stark_params::Params {
        modulus: stark8::fp::P,
        ext_degree: 3,
        log_domain: air.log_rows() + p.log_blowup,
        rate_bits: p.log_blowup,
        fold_log: stark8::fri::FOLD_LOG,
        queries: p.queries as u32,
        query_grind: p.query_grind,
        query_chunks_log: 0,
        commit_grind: p.commit_grind,
        deep_grind: p.deep_grind,
        deep_lines: 2,
        log_trace: air.log_rows(),
        max_degree: air.max_degree() as u32,
        constraints: (air.constraints() + air.row_constraints().len() + air.boundaries().len())
            as u32,
        final_log: p.final_log,
        m: 64,
    }
}
