// NONOS Operating System (AGPL-3.0-or-later)

//! The query positions a proof's transcript draws, from the parts sent before
//! the openings. A compact encoding needs them to know which leaves it holds;
//! the verifier draws the same positions again and checks everything, so a
//! replay that disagreed with it could only make an honest proof fail.

use super::{draw_z, start, Params, Proof};
use crate::air::Air;
use crate::hash::{Challenger, Hash};
use alloc::vec::Vec;

/// Layer 0's query positions of `proof` for `air` under `p`; None when the
/// claims at z, the FRI roots or the last layer have the wrong counts.
pub fn positions<H: Hash, A: Air>(air: &A, proof: &Proof, p: &Params) -> Option<Vec<usize>> {
    let d = super::domains_of(air, p)?;
    let f = p.fri(&d);
    let folds = f.folds() as usize;
    let shape = proof.trace_z.len() == air.width()
        && proof.trace_gz.len() == air.width()
        && proof.comp_z.len() == d.chunks
        && proof.fri.roots.len() == folds
        && proof.fri.commit_nonces.len() == folds
        && proof.fri.last.len() == 1 << f.last_log_degree();
    if !shape {
        return None;
    }
    let mut t: H::Challenger = start(air, p);
    t.absorb_digest(&proof.trace_root);
    t.draw_fp3();
    t.absorb_digest(&proof.comp_root);
    draw_z(&mut t, &d);
    t.absorb_fp3(&proof.trace_z);
    t.absorb_fp3(&proof.trace_gz);
    t.absorb_fp3(&proof.comp_z);
    t.check_grind(proof.deep_nonce, p.deep_grind);
    for _ in 0..2 * air.width() + d.chunks {
        t.draw_fp3();
    }
    for (root, &nonce) in proof.fri.roots.iter().zip(&proof.fri.commit_nonces) {
        t.absorb_digest(root);
        t.check_grind(nonce, p.commit_grind);
        t.draw_fp3();
    }
    t.absorb_fp3(&proof.fri.last);
    t.check_grind(proof.fri.query_nonce, p.query_grind);
    Some((0..p.queries).map(|_| t.draw_index(f.log_n)).collect())
}
