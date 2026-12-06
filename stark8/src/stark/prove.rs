// NONOS Operating System (AGPL-3.0-or-later)

//! The prover, in transcript order.

use super::domain::{Domains, SHIFT};
use super::{compose, deep, draw_z, powers, rows, start, Params, Proof};
use crate::air::Air;
use crate::fp::Fp;
use crate::fp3::Fp3;
use crate::ntt::intt;
use alloc::vec::Vec;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProveError {
    /// The trace's shape differs from the AIR's.
    Shape,
    /// The trace breaks a constraint.
    Unsatisfied,
}

/// Prove that `trace` (columns of 2^log_rows values) satisfies `air`.
pub fn prove<A: Air>(air: &A, trace: &[Vec<Fp>], p: &Params) -> Result<Proof, ProveError> {
    let d = Domains::new(air.log_rows(), air.max_degree(), p.log_blowup);
    let bad_periodic =
        !super::periodic::fits(&air.periodic(), d.n()) || !super::caps::admits(air, p);
    if bad_periodic || trace.len() != air.width() || trace.iter().any(|c| c.len() != d.n()) {
        return Err(ProveError::Shape);
    }
    let coeffs: Vec<Vec<Fp>> = trace
        .iter()
        .map(|c| {
            let mut c = c.clone();
            intt(&mut c);
            c
        })
        .collect();
    let mut t = start(air, p);
    let trace_tree = rows::commit(&coeffs, &d);
    t.absorb(&trace_tree.root());
    let alpha = powers(t.draw_fp3(), air.constraints() + air.boundaries().len());
    let chunks = compose::chunks(air, &coeffs, &d, &alpha).ok_or(ProveError::Unsatisfied)?;
    let comp = compose::as_base_columns(&chunks);
    let comp_tree = rows::commit(&comp, &d);
    t.absorb(&comp_tree.root());

    let z = draw_z(&mut t, &d);
    let gz = z.scale(d.g());
    let at = |cols: &[Vec<Fp>], x: Fp3| -> Vec<Fp3> {
        cols.iter()
            .map(|c| {
                c.iter()
                    .rev()
                    .fold(Fp3::ZERO, |acc, &a| acc * x + Fp3::from_base(a))
            })
            .collect()
    };
    let trace_z = at(&coeffs, z);
    let trace_gz = at(&coeffs, gz);
    let comp_z: Vec<Fp3> = chunks
        .iter()
        .map(|h| h.iter().rev().fold(Fp3::ZERO, |acc, &a| acc * z + a))
        .collect();
    t.absorb_fp3(&trace_z);
    t.absorb_fp3(&trace_gz);
    t.absorb_fp3(&comp_z);
    let deep_nonce = t.grind(p.deep_grind);
    let gammas: Vec<Fp3> = (0..2 * air.width() + d.chunks)
        .map(|_| t.draw_fp3())
        .collect();
    let claims = deep::Claims {
        z,
        gz,
        trace_z: &trace_z,
        trace_gz: &trace_gz,
        comp_z: &comp_z,
        gammas: &gammas,
    };
    let layer0 = deep::over_l(&claims, &coeffs, &comp, &d);
    let (fri, positions) = crate::fri::prove(layer0, SHIFT, &p.fri(&d), &mut t);
    let trace_rows = positions
        .iter()
        .map(|&i| rows::open(&coeffs, &trace_tree, &d, i))
        .collect();
    let comp_rows = positions
        .iter()
        .map(|&i| rows::open(&comp, &comp_tree, &d, i))
        .collect();
    Ok(Proof {
        trace_root: trace_tree.root(),
        comp_root: comp_tree.root(),
        trace_z,
        trace_gz,
        comp_z,
        deep_nonce,
        fri,
        trace_rows,
        comp_rows,
    })
}
