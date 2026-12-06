// NONOS Operating System (AGPL-3.0-or-later)
//! The WHIR verifier: every sumcheck message against the running claim,
//! every opened fiber under its root, every shift query's fold carried into
//! the claim as a constraint, and at the end the polynomial sent in the
//! clear against the claim and the last round's queries.

use super::poly::{eq_table, eval, fold_fiber, hypercube, powers};
use super::prove::{leaf, quad, shift};
use super::{Params, Proof};
use stark8::fp::Fp;
use stark8::fp3::Fp3;
use stark8::hash::{Hash, Keccak25};
use stark8::merkle::verify_with;
use stark8::transcript::Transcript;

/// eq of one variable: p a + (1 - p)(1 - a).
fn eq1(p: Fp3, a: Fp3) -> Fp3 {
    p * a + (Fp3::ONE - p) * (Fp3::ONE - a)
}

pub fn verify(proof: &Proof, p: &Params, t: &mut Transcript) -> Result<(), &'static str> {
    let shape = proof.rounds.len() == p.rounds && proof.last.len() == 1 << p.final_vars();
    if !shape {
        return Err("shape");
    }
    let mut root = proof.root;
    t.absorb(&root);
    let z = t.draw_fp3();
    t.absorb_fp3(&[proof.ood]);
    // The claim: Σ_b f̂(b) Σ_c coef_c eq(point_c, b) = σ.
    let mut cons: Vec<(Fp3, Vec<Fp3>)> = vec![(Fp3::ONE, powers(z, p.m))];
    let mut sigma = proof.ood;
    for (i, r) in proof.rounds.iter().enumerate() {
        let last = i + 1 == p.rounds;
        let ok = r.sumcheck.len() == p.k
            && r.fold_nonces.len() == p.k
            && r.openings.len() == p.queries[i]
            && r.next.is_some() != last;
        if !ok {
            return Err("shape");
        }
        let mut alphas = Vec::new();
        for (h, &nonce) in r.sumcheck.iter().zip(&r.fold_nonces) {
            if h[0] + h[1] != sigma {
                return Err("sumcheck");
            }
            t.absorb_fp3(h);
            if !t.check_grind(nonce, p.fold_grind) {
                return Err("grind");
            }
            let a = t.draw_fp3();
            sigma = quad(h, a);
            for (coef, pt) in cons.iter_mut() {
                *coef = *coef * eq1(pt[0], a);
                pt.remove(0);
            }
            alphas.push(a);
        }
        let mut new = Vec::new();
        if let Some((nroot, y)) = r.next {
            t.absorb(&nroot);
            let z = t.draw_fp3();
            t.absorb_fp3(&[y]);
            new.push((z, y));
        }
        if !t.check_grind(r.query_nonce, p.query_grind[i]) {
            return Err("grind");
        }
        let ld = p.log_domain(i);
        let depth = ld - p.k as u32;
        for o in &r.openings {
            if t.draw_index(depth) != o.leaf || o.values.len() != 1 << p.k {
                return Err("position");
            }
            let h = leaf(&o.salt, &o.values);
            if !verify_with(&root, o.leaf, h, &o.path, depth, 1, Keccak25::node) {
                return Err("path");
            }
            let x = shift(i) * Fp::root_of_unity(ld).pow(o.leaf as u64);
            let v = fold_fiber(&o.values, x, &alphas);
            let y = Fp3::from_base(x.pow(1 << p.k));
            if last && v != eval(&proof.last, y) {
                return Err("last");
            }
            new.push((y, v));
        }
        if let Some((nroot, _)) = r.next {
            let g = t.draw_fp3();
            let (mut gp, mv) = (g, p.m - p.k * (i + 1));
            for (pt, v) in new {
                cons.push((gp, powers(pt, mv)));
                sigma = sigma + gp * v;
                gp = gp * g;
            }
            root = nroot;
        }
    }
    t.absorb_fp3(&proof.last);
    let f = hypercube(&proof.last);
    let mut total = Fp3::ZERO;
    for (coef, pt) in &cons {
        let e = eq_table(pt);
        total = total + *coef * f.iter().zip(&e).fold(Fp3::ZERO, |a, (x, y)| a + *x * *y);
    }
    if total != sigma {
        return Err("final");
    }
    Ok(())
}
