// NONOS Operating System (AGPL-3.0-or-later)

//! Does a T1 proof with too few random rows publish linear forms of the
//! witness? Unknowns Y_ij = T_j(g x_i), the next row at each query. The
//! composition opened at x_i gives three F_p equations in them (the AIR
//! linearized in the next row, under every divisor), and the masks leave
//! per column a cokernel: combinations of the column view that the random
//! rows do not reach, each a witness form plus a combination of the Y_ij.
//! A combination of both that clears every Y_ij is a witness form the
//! proof fixes: the stacked left kernel less that of the composition rows.

mod dual;
mod lin;

use air8::shield::{air::TransferAir, fixture::example, trace::trace};
use dual::{D, W};
use stark8::air::Air;
use stark8::fp3::Fp3;
use stark8::ntt::intt;
use stark8::stark::{domain::Domains, periodic, rows::row_at, rowsets, zk, T1};
use stark8::Fp;

/// (forms fixed, cokernel per column, whether the next row enters
/// nonlinearly) for `margin`. `uniform` gives every query the next-row
/// coefficients of the first, the case that leaks: a control.
fn leak(margin: u32, uniform: bool) -> (usize, usize, bool) {
    let w = example();
    let air = TransferAir::new(&w.words()).expect("words");
    let q = T1.queries;
    let d = Domains::new(air.log_rows(), air.max_degree(), T1.log_blowup, q, margin).unwrap();
    let (n, g) = (d.n(), d.g());
    let mut rng = zk::Rng::new(b"zk leak");
    let mut cols = trace(&w);
    zk::randomize_rows(&mut cols, d.zk_rows, &mut rng);
    cols.iter_mut().for_each(|c| intt(c));
    let per = periodic::coeffs(&air.periodic());
    let (nc, sets, which) = (air.constraints(), air.row_sets(), air.row_constraints());
    let a = rng.fp3();
    let alpha: Vec<Fp3> = (0..nc + which.len()).map(|c| a.pow(c as u64)).collect();
    let xs: Vec<Fp> = (0..q)
        .map(|_| d.l_point(rng.fp().value() as usize % (1 << d.log_l())))
        .collect();
    let mut nonlinear = false;
    let mut m: Vec<Vec<Fp>> = Vec::new();
    let mut first: Vec<Fp3> = Vec::new();
    for (i, &x) in xs.iter().enumerate() {
        let (cur, nxt) = (row_at(&cols, x), row_at(&cols, x * g));
        let pv: Vec<D> = periodic::at(&per, x, n).into_iter().map(D::from).collect();
        let grad = |shift: Fp| {
            let c: Vec<D> = cur.iter().map(|&v| D::from(v)).collect();
            let y: Vec<D> = (0..W).map(|j| D::var(nxt[j] + shift, j)).collect();
            let (mut out, mut rout) = (
                vec![D::from(Fp::ZERO); nc],
                vec![D::from(Fp::ZERO); which.len()],
            );
            air.eval(&c, &y, &pv, &mut out);
            air.eval_rows(&c, &y, &pv, &mut rout);
            (out, rout)
        };
        let (out, rout) = grad(Fp::ZERO);
        let (out2, rout2) = grad(Fp::new(7));
        let same = |a: &[D], b: &[D]| a.iter().zip(b).all(|(u, v)| u.d == v.d);
        nonlinear |= !same(&out, &out2) || !same(&rout, &rout2);
        let (zh, ex) = d.transition_parts(x);
        let t = ex * zh.inv();
        let zs: Vec<Fp> = sets
            .iter()
            .map(|s| rowsets::vanishing(s, g, x).inv())
            .collect();
        let beta: Vec<Fp3> = (0..W)
            .map(|j| {
                let tr = out
                    .iter()
                    .zip(&alpha)
                    .fold(Fp3::ZERO, |s, (o, a)| s + a.scale(o.d[j]));
                let rs = rout
                    .iter()
                    .zip(&which)
                    .enumerate()
                    .fold(Fp3::ZERO, |s, (r, (o, &k))| {
                        s + alpha[nc + r].scale(o.d[j] * zs[k])
                    });
                tr.scale(t) + rs
            })
            .collect();
        if i == 0 {
            first = beta.clone();
        }
        let beta = if uniform { &first } else { &beta };
        for k in 0..3 {
            let mut row = vec![Fp::ZERO; q * W];
            (0..W).for_each(|j| row[i * W + j] = beta[j].c[k]);
            m.push(row);
        }
    }
    let h_free = 3 * q - lin::rank(m.clone());
    let masked: Vec<usize> = (n - d.zk_rows..n).collect();
    let coker = lin::cokernel(&xs, rng.fp3(), &masked, n, g);
    for c in &coker {
        for j in 0..W {
            let mut row = vec![Fp::ZERO; q * W];
            (0..q).for_each(|i| row[i * W + j] = c[2 * i + 1]);
            m.push(row);
        }
    }
    let all_free = m.len() - lin::rank(m);
    (all_free - h_free, coker.len(), nonlinear)
}

#[test]
fn the_t1_margin_leaves_no_cokernel() {
    for uniform in [false, true] {
        assert_eq!(leak(T1.zk_margin, uniform), (0, 0, false));
    }
}

#[test]
fn the_format_8_margin_at_the_t1_shape() {
    let (forms, coker, nonlinear) = leak(2, false);
    let (control, ..) = leak(2, true);
    eprintln!(
        "margin 2: {forms} forms, control {control}, cokernel {coker}, nonlinear {nonlinear}"
    );
    assert_eq!((forms, coker, nonlinear, control), (0, 4, false, 12));
}
