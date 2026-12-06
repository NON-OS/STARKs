// NONOS Operating System (AGPL-3.0-or-later)
//! WHIR's round-by-round errors at the Johnson radius, summed. A fold of one
//! variable is the line generator (1, α): its mutual correlated agreement
//! error is (m + 1/2)^7 n² / (3 ρ^{3/2} |F|) (Bordage, Chiesa, Guan and
//! Manzur, CCC 2026, Theorem 5 with d = 1), on that round's code, plus the
//! sumcheck's 2/|F|. An out-of-domain sample errs with at most
//! ℓ² 2^{m_i} / (2|F|), ℓ = (m + 1/2)/√ρ the Johnson list size; the
//! combination with ℓ (t + 2)/|F|; the shift queries with
//! ((1 + 1/2m)√ρ_i)^t, each after its grind.

use super::Params;

/// Every term's log2 error, named, and their sum's bits.
pub fn report(p: &Params, mm: f64) -> (Vec<(String, f64)>, f64) {
    let field = 3.0 * (stark8::fp::P as f64).log2();
    let mut terms = Vec::new();
    for i in 0..p.rounds {
        let n = p.log_domain(i) as f64;
        let mi = (p.m - p.k * i) as f64;
        let rho = mi - n; // log2
        let list = (mm + 0.5).log2() - rho / 2.0;
        let mca = 7.0 * (mm + 0.5).log2() + 2.0 * n - 1.5 * rho - 3f64.log2() - field;
        let fold = (mca.exp2() + (2.0 - field).exp2()).log2() - p.fold_grind as f64;
        for j in 0..p.k {
            terms.push((format!("round {i} fold {j}"), fold));
        }
        terms.push((
            format!("round {i} out of domain"),
            2.0 * list + mi - 1.0 - field,
        ));
        let q = p.queries[i] as f64;
        let per = (1.0 + 1.0 / (2.0 * mm)).log2() + rho / 2.0;
        terms.push((
            format!("round {i} queries"),
            q * per - p.query_grind[i] as f64,
        ));
        terms.push((
            format!("round {i} combination"),
            list + (q + 2.0).log2() - field,
        ));
    }
    let sum: f64 = terms.iter().map(|(_, e)| e.exp2()).sum();
    (terms, -sum.log2())
}
