// NONOS Operating System (AGPL-3.0-or-later)

//! The soundness of a FRI-based STARK parameter set, stated two ways.
//!
//! **Provable** bits are measured round by round (ethSTARK documentation
//! v1.2, Theorem 5): a Fiat-Shamir prover may retry any one challenge alone,
//! so each round's error counts alone and a grind raises only the round it
//! precedes. Each FRI round is charged the Johnson-radius proximity-gaps term
//! of Ben-Sasson, Carmon, Ishai, Kopparty and Saraf (2020), commit phase
//! included; the provable figure is the weakest round.
//!
//! **Total** bits sum every round's error instead: composition, out of
//! domain, DEEP, one fold per FRI layer, and the query phase, each under
//! the Johnson-radius bound of BCIKS20. It is the figure a pinned parameter
//! set must hold at 100 or more.
//!
//! The **capacity heuristic** (`Report::conjectured`) counts the queries at
//! `log2(1/ρ)` bits each, as the up-to-capacity proximity conjecture would
//! give, capped by what the challenge field can carry. That conjecture is
//! disproved (ePrint 2025/2046, 2026/782): the heuristic is printed for
//! comparison and is not a security level.
//!
//! Every figure is a pure function of [`Params`], so the same rule runs in a
//! gate (`no_std`), in CI, and in the Lean model that proves it.

#![cfg_attr(not(feature = "std"), no_std)]

mod log2;
pub mod points;
pub mod transfer;
mod rounds;

pub use log2::log2;
pub use rounds::{line_bits as rounds_line_bits, query_bits_each, Report, Round};

/// One parameter set, everything the soundness rule reads.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Params {
    /// The base field's modulus p.
    pub modulus: u64,
    /// The degree k of the extension every challenge is drawn from: |F| = p^k.
    pub ext_degree: u32,
    /// log2 of the FRI evaluation domain N.
    pub log_domain: u32,
    /// log2 of the inverse rate: ρ = 2^-rate_bits.
    pub rate_bits: u32,
    /// log2 of the folding radix.
    pub fold_log: u32,
    /// Query count q.
    pub queries: u32,
    /// Proof-of-work bits before the query draw.
    pub query_grind: u32,
    /// log2 of the chained nonces the query grind is searched as. A prover
    /// that wants a fresh draw keeps all but the last, so the grind is
    /// credited at `query_grind - query_chunks_log` bits (NKA-2026-016).
    pub query_chunks_log: u32,
    /// Proof-of-work bits before each folding challenge.
    pub commit_grind: u32,
    /// Proof-of-work bits before the DEEP batching coefficients.
    pub deep_grind: u32,
    /// Lines the DEEP round charges: one for independent coefficients
    /// (format 7), two for format 8, whose γ at z and γ' at gz are joined by
    /// δ: one affine space, error ε + 1/|K| ≤ 2ε (docs/03-soundness.md).
    pub deep_lines: u32,
    /// log2 of the trace length n.
    pub log_trace: u32,
    /// The highest constraint degree d; the composition has degree below d·n.
    pub max_degree: u32,
    /// The number of constraints batched by the composition challenge.
    pub constraints: u32,
    /// The last FRI layer, sent as coefficients, has degree below
    /// 2^final_log at most.
    pub final_log: u32,
    /// The Johnson proximity parameter m ≥ 3: the decoding radius is
    /// 1 - √ρ (1 + 1/2m), and the gaps term grows as (m + 1/2)^7.
    pub m: u32,
}

impl Params {
    /// The query grind's bits as a re-drawing prover pays them: the last of
    /// its chained nonces only.
    pub fn query_credit(&self) -> u32 {
        self.query_grind.saturating_sub(self.query_chunks_log)
    }

    /// log2 |F| for the challenge field.
    pub fn field_bits(&self) -> f64 {
        self.ext_degree as f64 * log2(self.modulus as f64)
    }

    /// FRI folds before the last layer: enough to bring the degree to
    /// 2^final_log or below, never below degree one. The same rule as
    /// `stark8::fri::Params::folds`.
    pub fn folds(&self) -> u32 {
        let log_d = self.log_domain - self.rate_bits;
        log_d
            .saturating_sub(self.final_log)
            .div_ceil(self.fold_log)
            .min(log_d / self.fold_log)
    }

    /// The best proximity parameter for this set: the m in `3..=64` that
    /// maximises the total, and that figure's report.
    pub fn best_m(&self) -> (Params, Report) {
        let mut best = (*self, Report::of(self));
        for m in 3..=64 {
            let p = Params { m, ..*self };
            let r = Report::of(&p);
            if r.provable > best.1.provable {
                best = (p, r);
            }
        }
        best
    }
}
