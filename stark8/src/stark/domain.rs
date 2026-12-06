// NONOS Operating System (AGPL-3.0-or-later)

//! The three domains a proof touches.
//!
//! - the trace domain H = <g>, n = 2^log_rows points;
//! - the evaluation domain E = s · <ω_E>, n · 2^e points with 2^e ≥ the
//!   composition's chunk count, where the quotient is computed;
//! - the commitment domain L = s · <ω_L>, n · 2^b points, rate 2^-b, where the
//!   trace and the composition chunks are committed and FRI runs.
//!
//! s is the multiplicative generator, outside every power-of-two subgroup, so
//! E and L never meet H and the quotient's denominators never vanish there.

use crate::fp::Fp;

/// The coset shift of E and L.
pub const SHIFT: Fp = Fp::GENERATOR;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Domains {
    pub log_rows: u32,
    /// The number of composition chunks, max_degree - 1 (at least one).
    pub chunks: usize,
    /// log2 of E's blowup over H: the chunk count rounded up to a power of two.
    pub log_eval_blowup: u32,
    /// log2 of L's blowup over H: the inverse rate.
    pub log_blowup: u32,
}

impl Domains {
    pub fn new(log_rows: u32, max_degree: usize, log_blowup: u32) -> Domains {
        let chunks = max_degree.saturating_sub(1).max(1);
        Domains {
            log_rows,
            chunks,
            log_eval_blowup: chunks.next_power_of_two().trailing_zeros(),
            log_blowup,
        }
    }

    pub fn n(&self) -> usize {
        1 << self.log_rows
    }

    /// The trace domain's generator g.
    pub fn g(&self) -> Fp {
        Fp::root_of_unity(self.log_rows)
    }

    pub fn log_l(&self) -> u32 {
        self.log_rows + self.log_blowup
    }

    /// The point of L at natural index i.
    pub fn l_point(&self, i: usize) -> Fp {
        SHIFT * Fp::root_of_unity(self.log_l()).pow(i as u64)
    }
}

/// `x^n - 1` divided by `x - g^{n-1}`: zero on every row but the last, where
/// a transition constraint has no next row.
pub fn transition_divisor<F: crate::field::Field>(x: F, n: usize, g_last: Fp) -> (F, F) {
    let mut xn = x;
    for _ in 0..n.trailing_zeros() {
        xn = xn.square();
    }
    (xn - F::ONE, x - F::from(g_last))
}
