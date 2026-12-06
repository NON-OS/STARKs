// NONOS Operating System (AGPL-3.0-or-later)

//! The composition: every constraint over its divisor, batched by powers of α,
//! computed on E one coset at a time and split into chunks of degree below n:
//!
//!   H(x) = Σ_c α^c C_c(x) (x - g^{n-1}) / (x^n - 1)
//!        + Σ_b α^{C+b} (t_b(x) - v_b) / (x - g^{r_b}),     H = Σ_j x^{jn} H_j.
//!
//! On a coset `σ <ω_n>` the next row of point k is point k + 1 (g = ω_n), and
//! x^n = σ^n for every point, so the transition divisor costs one inversion a
//! coset. A trace that breaks a constraint leaves H above the chunks' degree,
//! and the prover refuses it rather than emit a proof that cannot verify.

use super::domain::{transition_divisor, Domains, SHIFT};
use crate::air::Air;
use crate::fp::Fp;
use crate::fp3::Fp3;
use crate::ntt::{coset_evals, intt};
use alloc::vec;
use alloc::vec::Vec;

/// Inverses of nonzero `xs` with one field inversion.
pub fn batch_inv(xs: &[Fp]) -> Vec<Fp> {
    let mut acc = Vec::with_capacity(xs.len());
    let mut p = Fp::ONE;
    for &x in xs {
        acc.push(p);
        p = p * x;
    }
    let mut inv = p.inv();
    let mut out = vec![Fp::ZERO; xs.len()];
    for i in (0..xs.len()).rev() {
        out[i] = acc[i] * inv;
        inv = inv * xs[i];
    }
    out
}

/// The chunks H_j as coefficient vectors over F_p³, or None if the trace does
/// not satisfy the AIR.
pub fn chunks<A: Air>(
    air: &A,
    trace: &[Vec<Fp>],
    d: &Domains,
    alpha: &[Fp3],
) -> Option<Vec<Vec<Fp3>>> {
    let (n, e) = (d.n(), 1usize << d.log_eval_blowup);
    let w_e = Fp::root_of_unity(d.log_rows + d.log_eval_blowup);
    let g_last = d.g().pow(n as u64 - 1);
    let per = super::periodic::coeffs(&air.periodic());
    let bounds = air.boundaries();
    let rows: Vec<Fp> = bounds.iter().map(|b| d.g().pow(b.row as u64)).collect();
    let (nc, mut h) = (air.constraints(), vec![Fp3::ZERO; n * e]);
    let mut out = vec![Fp::ZERO; nc];
    let mut sigma = SHIFT;
    for j in 0..e {
        let cols: Vec<Vec<Fp>> = trace.iter().map(|c| coset_evals(c, sigma, n)).collect();
        let per_c = super::periodic::on_coset(&per, sigma, n);
        let mut pv = vec![Fp::ZERO; per.len()];
        let (xn1, _) = transition_divisor(sigma, n, g_last);
        let zinv = xn1.inv();
        let mut xs = Vec::with_capacity(n);
        let mut x = sigma;
        for _ in 0..n {
            xs.push(x);
            x = x * d.g();
        }
        let binv: Vec<Vec<Fp>> = rows
            .iter()
            .map(|&r| batch_inv(&xs.iter().map(|&x| x - r).collect::<Vec<_>>()))
            .collect();
        let (mut cur, mut nxt) = (vec![Fp::ZERO; trace.len()], vec![Fp::ZERO; trace.len()]);
        for k in 0..n {
            for (c, col) in cols.iter().enumerate() {
                cur[c] = col[k];
                nxt[c] = col[(k + 1) % n];
            }
            for (v, col) in pv.iter_mut().zip(&per_c) {
                *v = col[k % col.len()];
            }
            air.eval(&cur, &nxt, &pv, &mut out);
            let t = (xs[k] - g_last) * zinv;
            let mut acc = Fp3::ZERO;
            for (c, &v) in out.iter().enumerate() {
                acc = acc + alpha[c].scale(v * t);
            }
            for (bi, b) in bounds.iter().enumerate() {
                acc = acc + alpha[nc + bi].scale((cur[b.column] - b.value) * binv[bi][k]);
            }
            h[j + e * k] = acc;
        }
        sigma = sigma * w_e;
    }
    let mut parts: [Vec<Fp>; 3] = core::array::from_fn(|c| h.iter().map(|v| v.c[c]).collect());
    for p in parts.iter_mut() {
        intt(p);
    }
    let (s_inv, mut s_pow) = (SHIFT.inv(), Fp::ONE);
    let coeffs: Vec<Fp3> = (0..n * e)
        .map(|i| {
            let v = Fp3::new(parts[0][i], parts[1][i], parts[2][i]).scale(s_pow);
            s_pow = s_pow * s_inv;
            v
        })
        .collect();
    if coeffs[d.chunks * n..].iter().any(|&c| c != Fp3::ZERO) {
        return None;
    }
    Some(
        coeffs[..d.chunks * n]
            .chunks(n)
            .map(<[Fp3]>::to_vec)
            .collect(),
    )
}

/// The chunks as 3·chunks base-field columns, chunk j coordinate c at 3j + c.
pub fn as_base_columns(chunks: &[Vec<Fp3>]) -> Vec<Vec<Fp>> {
    chunks
        .iter()
        .flat_map(|h| (0..3).map(move |c| h.iter().map(|v| v.c[c]).collect()))
        .collect()
}
