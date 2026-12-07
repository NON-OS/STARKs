// NONOS Operating System (AGPL-3.0-or-later)
//! A round's word: the polynomial on its domain, cut into fibers of 2^k
//! values, each a salted leaf; and the sumcheck's quadratic.

use super::Params;
use stark8::fp::Fp;
use stark8::fp3::Fp3;
use stark8::hash::{Hash, Keccak25};
use stark8::merkle::Tree;
use stark8::ntt::coset_evals;
use stark8::stark::salt::{salted, Salts};

/// The shift of round i's domain: 7^(2^i).
pub fn shift(i: usize) -> Fp {
    Fp::GENERATOR.pow(1 << i)
}

/// Round i's word: f on its domain, as 2^k-value fibers under one tree.
pub struct Word {
    pub fibers: Vec<Vec<Fp3>>,
    pub tree: Tree,
}

pub fn commit(c: &[Fp3], p: &Params, i: usize, salts: &Salts) -> Word {
    let n = 1usize << p.log_domain(i);
    let coord = |j: usize| -> Vec<Fp> {
        let mut v: Vec<Fp> = c.iter().map(|x| x.c[j]).collect();
        v.resize(n, Fp::ZERO);
        coset_evals(&v, shift(i), n)
    };
    let cols = [coord(0), coord(1), coord(2)];
    let (leaves, span) = (n >> p.k, 1usize << p.k);
    let fibers: Vec<Vec<Fp3>> = (0..leaves)
        .map(|l| {
            (0..span)
                .map(|j| {
                    let t = l + j * leaves;
                    Fp3::new(cols[0][t], cols[1][t], cols[2][t])
                })
                .collect()
        })
        .collect();
    let digests = fibers
        .iter()
        .enumerate()
        .map(|(l, f)| leaf(&salts.salt(i as u8, l), f))
        .collect();
    Word {
        fibers,
        tree: Tree::new_with(digests, 1, Keccak25::nodes),
    }
}

pub fn leaf(salt: &[Fp; 2], f: &[Fp3]) -> stark8::merkle::Digest {
    let row: Vec<Fp> = f.iter().flat_map(|v| v.c).collect();
    Keccak25::leaf(&salted(salt, &row))
}

/// h at α from h(0), h(1), h(2): the quadratic through them.
pub fn quad(h: &[Fp3; 3], a: Fp3) -> Fp3 {
    let (one, two) = (Fp3::ONE, Fp3::ONE + Fp3::ONE);
    let half = Fp::new(2).inv();
    let l0 = (a - one) * (a - two).scale(half);
    let l1 = Fp3::ZERO - a * (a - two);
    let l2 = a * (a - one).scale(half);
    h[0] * l0 + h[1] * l1 + h[2] * l2
}
