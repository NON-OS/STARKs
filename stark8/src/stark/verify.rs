// NONOS Operating System (AGPL-3.0-or-later)

//! The verifier: replay the transcript, check the composition identity at z,
//! run FRI, and tie every query's FRI value to the committed rows.

use super::domain::{transition_divisor, Domains, SHIFT};
use super::{deep, draw_z, powers, start, Params, Proof};
use crate::air::Air;
use crate::fp3::Fp3;
use crate::merkle::{leaf, verify as path_ok};
use alloc::vec;
use alloc::vec::Vec;

/// Why a proof was refused.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    /// A count or length differs from what the AIR and parameters fix.
    Shape,
    /// The DEEP grind's nonce does not meet its bits.
    Grind,
    /// The claims at z do not satisfy the composition identity.
    OutOfDomain,
    /// FRI refused.
    Fri(crate::fri::verify::Refusal),
    /// A row is not under its root.
    Path,
    /// A row's DEEP value differs from FRI's layer 0.
    Deep,
}

pub fn verify<A: Air>(air: &A, proof: &Proof, p: &Params) -> Result<(), Refusal> {
    if !super::caps::admits(air, p) {
        return Err(Refusal::Shape);
    }
    let d = Domains::new(air.log_rows(), air.max_degree(), p.log_blowup);
    let w = air.width();
    let shape = proof.trace_z.len() == w
        && proof.trace_gz.len() == w
        && proof.comp_z.len() == d.chunks
        && proof.trace_rows.len() == p.queries
        && proof.comp_rows.len() == p.queries
        && proof.trace_rows.iter().all(|r| r.values.len() == w)
        && proof
            .comp_rows
            .iter()
            .all(|r| r.values.len() == 3 * d.chunks);
    if !shape {
        return Err(Refusal::Shape);
    }
    let mut t = start(air, p);
    t.absorb(&proof.trace_root);
    let bounds = air.boundaries();
    let alpha = powers(t.draw_fp3(), air.constraints() + bounds.len());
    t.absorb(&proof.comp_root);
    let z = draw_z(&mut t, &d);
    let gz = z.scale(d.g());

    // H(z) from the claims, against Σ z^{jn} H_j(z).
    let per = air.periodic();
    if !super::periodic::fits(&per, d.n()) {
        return Err(Refusal::Shape);
    }
    let per_z = super::periodic::at(&super::periodic::coeffs(&per), z, d.n());
    let mut c = vec![Fp3::ZERO; air.constraints()];
    air.eval(&proof.trace_z, &proof.trace_gz, &per_z, &mut c);
    let g_last = d.g().pow(d.n() as u64 - 1);
    let (zn1, zg) = transition_divisor(z, d.n(), g_last);
    let tf = zg * zn1.inv();
    let mut h = c
        .iter()
        .zip(&alpha)
        .fold(Fp3::ZERO, |acc, (&v, &a)| acc + a * v * tf);
    for (b, &a) in bounds.iter().zip(&alpha[air.constraints()..]) {
        if b.column >= w || b.row >= d.n() {
            return Err(Refusal::Shape);
        }
        let den = (z - Fp3::from_base(d.g().pow(b.row as u64))).inv();
        h = h + a * (proof.trace_z[b.column] - Fp3::from_base(b.value)) * den;
    }
    let zn = zn1 + Fp3::ONE;
    let chunks = proof
        .comp_z
        .iter()
        .rev()
        .fold(Fp3::ZERO, |acc, &v| acc * zn + v);
    if h != chunks {
        return Err(Refusal::OutOfDomain);
    }

    t.absorb_fp3(&proof.trace_z);
    t.absorb_fp3(&proof.trace_gz);
    t.absorb_fp3(&proof.comp_z);
    if !t.check_grind(proof.deep_nonce, p.deep_grind) {
        return Err(Refusal::Grind);
    }
    let gammas: Vec<Fp3> = (0..2 * w + d.chunks).map(|_| t.draw_fp3()).collect();
    let fri_p = p.fri(&d);
    let layer0 = crate::fri::verify(&proof.fri, SHIFT, &fri_p, &mut t).map_err(Refusal::Fri)?;
    let claims = deep::Claims {
        z,
        gz,
        trace_z: &proof.trace_z,
        trace_gz: &proof.trace_gz,
        comp_z: &proof.comp_z,
        gammas: &gammas,
    };
    let m = 1usize << (d.log_l() - crate::fri::FOLD_LOG);
    for ((&(pos, ref vals), tr), cr) in layer0.iter().zip(&proof.trace_rows).zip(&proof.comp_rows) {
        if !path_ok(&proof.trace_root, pos, leaf(&tr.values), &tr.path)
            || !path_ok(&proof.comp_root, pos, leaf(&cr.values), &cr.path)
        {
            return Err(Refusal::Path);
        }
        let x = Fp3::from_base(d.l_point(pos));
        let v = deep::at(
            &claims,
            &tr.values,
            &cr.values,
            (x - z).inv(),
            (x - gz).inv(),
        );
        if v != vals[pos / m] {
            return Err(Refusal::Deep);
        }
    }
    Ok(())
}
