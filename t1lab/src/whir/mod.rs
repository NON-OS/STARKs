// NONOS Operating System (AGPL-3.0-or-later)
//! WHIR (Arnon, Chiesa, Fenzi and Yogev, Eurocrypt 2025) as a proximity test
//! for one polynomial of degree below 2^m, beside format 8's FRI, to measure
//! its bytes. Each round folds k variables by sumcheck against the
//! constraints so far, commits the folded polynomial on a domain half the
//! size (so the rate improves by 2^(k-1)), answers one out-of-domain sample,
//! and opens shift queries on the previous word, whose folds become the next
//! round's constraints. The last folded polynomial is sent in the clear.
//!
//! Leaves are salted and hashed with 25-byte Keccak (`stark8::hash::Keccak25`)
//! as in the compact FRI measurements; a leaf is a fiber of 2^k values.

pub mod poly;
pub mod prove;
pub mod sound;
pub mod verify;
pub mod word;

use stark8::fp::Fp;
use stark8::fp3::Fp3;
use stark8::merkle::Digest;

#[derive(Clone, Debug)]
pub struct Params {
    /// log2 of the degree bound.
    pub m: usize,
    pub log_blowup: u32,
    /// Variables folded a round.
    pub k: usize,
    pub rounds: usize,
    /// Shift queries in each round.
    pub queries: Vec<usize>,
    /// Grind bits before each round's queries.
    pub query_grind: Vec<u32>,
    /// Grind bits before each folding challenge.
    pub fold_grind: u32,
}

impl Params {
    /// Variables left in the polynomial sent in the clear.
    pub fn final_vars(&self) -> usize {
        self.m - self.k * self.rounds
    }
    /// log2 of round i's domain: the first is 2^(m + b), each next half.
    pub fn log_domain(&self, i: usize) -> u32 {
        self.m as u32 + self.log_blowup - i as u32
    }
}

/// One opened fiber: its leaf index, salt, 2^k values, path.
#[derive(Clone, Debug)]
pub struct Opening {
    pub leaf: usize,
    pub salt: [Fp; 2],
    pub values: Vec<Fp3>,
    pub path: Vec<Digest>,
}

#[derive(Clone, Debug, Default)]
pub struct Round {
    /// Each folded variable's sumcheck message: h(0), h(1), h(2).
    pub sumcheck: Vec<[Fp3; 3]>,
    pub fold_nonces: Vec<u64>,
    /// The next word's root and out-of-domain answer; none in the last round.
    pub next: Option<(Digest, Fp3)>,
    pub query_nonce: u64,
    pub openings: Vec<Opening>,
}

#[derive(Clone, Debug)]
pub struct Proof {
    pub root: Digest,
    pub ood: Fp3,
    pub rounds: Vec<Round>,
    pub last: Vec<Fp3>,
}

impl Proof {
    /// Bytes on a compact wire: 25-byte digests, one multiproof a tree, each
    /// distinct leaf once.
    pub fn bytes(&self, p: &Params) -> usize {
        let (dig, e) = (25, 24);
        let mut n = dig + e + e * self.last.len();
        for (i, r) in self.rounds.iter().enumerate() {
            n += 3 * e * r.sumcheck.len() + 8 * r.fold_nonces.len() + 8;
            n += r.next.map_or(0, |_| dig + e);
            let idx: Vec<usize> = r.openings.iter().map(|o| o.leaf).collect();
            let distinct = stark8::multiproof::distinct(&idx).len();
            n += distinct * (16 + e * (1 << p.k));
            let depth = p.log_domain(i) - p.k as u32;
            n += dig * stark8::multiproof::len(&idx, depth);
        }
        n
    }
}
