// NONOS Operating System (AGPL-3.0-or-later)
//! The WHIR prover, in transcript order.

use super::poly::{eq_table, eval, fold_coeffs, fold_fiber, fold_table, hypercube, powers};
pub use super::word::{commit, leaf, quad, shift};
use super::{Opening, Params, Proof, Round};
use stark8::fp::Fp;
use stark8::fp3::Fp3;
use stark8::stark::salt::Salts;
use stark8::transcript::Transcript;

/// Prove that `coeffs` (2^m of them) has degree below 2^m.
pub fn prove(coeffs: &[Fp3], p: &Params, t: &mut Transcript, entropy: &[u8]) -> Proof {
    let salts = Salts::new(entropy);
    let mut c = coeffs.to_vec();
    let mut word = commit(&c, p, 0, &salts);
    let root = word.tree.root();
    t.absorb(&root);
    let z = t.draw_fp3();
    let ood = eval(&c, z);
    t.absorb_fp3(&[ood]);
    let (mut f, mut w) = (hypercube(&c), eq_table(&powers(z, p.m)));
    let mut rounds = Vec::new();
    for i in 0..p.rounds {
        let mut r = Round::default();
        let mut alphas = Vec::new();
        for _ in 0..p.k {
            let h: [Fp3; 3] = core::array::from_fn(|s| {
                let s3 = Fp3::from_base(Fp::new(s as u64));
                f.chunks(2).zip(w.chunks(2)).fold(Fp3::ZERO, |acc, (a, b)| {
                    acc + (a[0] + s3 * (a[1] - a[0])) * (b[0] + s3 * (b[1] - b[0]))
                })
            });
            t.absorb_fp3(&h);
            r.fold_nonces.push(t.grind(p.fold_grind));
            let a = t.draw_fp3();
            (f, w, c) = (fold_table(&f, a), fold_table(&w, a), fold_coeffs(&c, a));
            r.sumcheck.push(h);
            alphas.push(a);
        }
        let last = i + 1 == p.rounds;
        let next = (!last).then(|| commit(&c, p, i + 1, &salts));
        let mut point = Vec::new();
        if let Some(nw) = &next {
            t.absorb(&nw.tree.root());
            let z = t.draw_fp3();
            let y = eval(&c, z);
            t.absorb_fp3(&[y]);
            r.next = Some((nw.tree.root(), y));
            point.push((z, y));
        }
        r.query_nonce = t.grind(p.query_grind[i]);
        let ld = p.log_domain(i);
        let w_i = Fp::root_of_unity(ld);
        for _ in 0..p.queries[i] {
            let l = t.draw_index(ld - p.k as u32);
            let x = shift(i) * w_i.pow(l as u64);
            let v = fold_fiber(&word.fibers[l], x, &alphas);
            point.push((Fp3::from_base(x.pow(1 << p.k)), v));
            r.openings.push(Opening {
                leaf: l,
                salt: salts.salt(i as u8, l),
                values: word.fibers[l].clone(),
                path: word.tree.path(l),
            });
        }
        if !last {
            let g = t.draw_fp3();
            let (mut gp, mv) = (g, p.m - p.k * (i + 1));
            for (zp, _) in point {
                let e = eq_table(&powers(zp, mv));
                w.iter_mut().zip(e).for_each(|(a, b)| *a = *a + gp * b);
                gp = gp * g;
            }
        }
        rounds.push(r);
        if let Some(nw) = next {
            word = nw;
        }
    }
    t.absorb_fp3(&c);
    Proof {
        root,
        ood,
        rounds,
        last: c,
    }
}
