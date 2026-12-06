// NONOS Operating System (AGPL-3.0-or-later)
//! Polynomials as WHIR reads them. A univariate f = Σ c_t X^t of degree below
//! 2^m is the multilinear f̂(X_1..X_m) with the same coefficients, X_j standing
//! for X^(2^(j-1)): f(z) = f̂(z, z², z⁴, …). Folding X_1 by α is the radix-2 FRI
//! fold: f'(Y) = even(Y) + α odd(Y).

use stark8::fp::Fp;
use stark8::fp3::Fp3;

/// f̂ on the hypercube: entry b is the sum of the coefficients whose index
/// is a subset of b's bits.
pub fn hypercube(c: &[Fp3]) -> Vec<Fp3> {
    let mut f = c.to_vec();
    let mut h = 1;
    while h < f.len() {
        for i in 0..f.len() {
            if i & h != 0 {
                f[i] = f[i] + f[i ^ h];
            }
        }
        h <<= 1;
    }
    f
}

/// eq(p, b) for every b of the hypercube, bit j of b standing for X_{j+1}.
pub fn eq_table(p: &[Fp3]) -> Vec<Fp3> {
    let mut t = vec![Fp3::ONE];
    for &pj in p {
        let lo: Vec<Fp3> = t.iter().map(|&v| v * (Fp3::ONE - pj)).collect();
        let hi: Vec<Fp3> = t.iter().map(|&v| v * pj).collect();
        t = lo;
        t.extend(hi);
    }
    t
}

/// eq(p, q) for two points.
pub fn eq(p: &[Fp3], q: &[Fp3]) -> Fp3 {
    p.iter().zip(q).fold(Fp3::ONE, |acc, (&a, &b)| {
        acc * (a * b + (Fp3::ONE - a) * (Fp3::ONE - b))
    })
}

/// The point (z, z², z⁴, …) of m coordinates.
pub fn powers(z: Fp3, m: usize) -> Vec<Fp3> {
    let mut p = Vec::with_capacity(m);
    let mut x = z;
    for _ in 0..m {
        p.push(x);
        x = x * x;
    }
    p
}

pub fn eval(c: &[Fp3], x: Fp3) -> Fp3 {
    c.iter().rev().fold(Fp3::ZERO, |acc, &a| acc * x + a)
}

/// Fold X_1 by α: c'_t = c_{2t} + α c_{2t+1}.
pub fn fold_coeffs(c: &[Fp3], a: Fp3) -> Vec<Fp3> {
    c.chunks(2).map(|p| p[0] + a * p[1]).collect()
}

/// Fold the first variable of a hypercube table by α.
pub fn fold_table(f: &[Fp3], a: Fp3) -> Vec<Fp3> {
    f.chunks(2).map(|p| p[0] + a * (p[1] - p[0])).collect()
}

/// The folded value at x^(2^k) from the 2^k values on the fiber
/// {x ζ^j}, ζ a primitive 2^k-th root, in the order j; α_1 first.
pub fn fold_fiber(vals: &[Fp3], x: Fp, alphas: &[Fp3]) -> Fp3 {
    let (mut v, mut x) = (vals.to_vec(), x);
    let mut zeta = Fp::root_of_unity(vals.len().trailing_zeros());
    let half_inv = Fp::new(2).inv();
    for &a in alphas {
        let h = v.len() / 2;
        let mut y = x;
        v = (0..h)
            .map(|j| {
                let (p, q) = (v[j], v[j + h]);
                let r = (p + q).scale(half_inv) + a * (p - q).scale(half_inv * y.inv());
                y = y * zeta;
                r
            })
            .collect();
        x = x * x;
        zeta = zeta * zeta;
    }
    v[0]
}
