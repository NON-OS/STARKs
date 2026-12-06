// NONOS Operating System (AGPL-3.0-or-later)

//! Each round's bits under the rule in the crate documentation.

use crate::{log2, Params};

/// The rounds of the protocol a Fiat-Shamir prover can retry one at a time.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Round {
    /// The composition challenge: powers of α batch C constraints.
    Composition,
    /// The out-of-domain point z.
    OutOfDomain,
    /// The DEEP batching coefficients, drawn independently: one line.
    Deep,
    /// One FRI fold at radix r: a curve of degree r - 1.
    Fold,
    /// The query draw.
    Query,
}

/// Every round's bits and the two headline figures.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Report {
    pub composition: f64,
    pub out_of_domain: f64,
    pub deep: f64,
    pub fold: f64,
    pub query: f64,
    /// The weakest round.
    pub provable: f64,
    /// Which round that is.
    pub weakest: Round,
    /// FRI folds, each its own round.
    pub folds: u32,
    /// Every round's error summed, fold counted once per layer.
    pub total: f64,
    /// `q · log2(1/ρ) + γ`: the query phase counted at capacity.
    pub capacity: f64,
    /// The capacity heuristic: the capacity, capped by a fold's `|F| / N`
    /// after its grind. Its up-to-capacity conjecture is disproved (ePrint
    /// 2025/2046, 2026/782); not a security level.
    pub conjectured: f64,
}

/// Bits of one line under the Johnson-radius gaps term
/// `ε = (m + 1/2)^7 · N² / (3 · ρ^{3/2} · |F|)`, written in log2 as
/// `log|F| + log 3 + 7 - 7 log(2m + 1) - 2 log N - 1.5 rate_bits`.
pub fn line_bits(p: &Params) -> f64 {
    p.field_bits() + log2(3.0) + 7.0
        - 7.0 * log2((2 * p.m + 1) as f64)
        - 2.0 * p.log_domain as f64
        - 1.5 * p.rate_bits as f64
}

/// 2^x for the error terms, without `std`: x is split into its integer part,
/// set in the exponent, and its fraction, by the series for e^(f ln 2).
pub fn exp2(x: f64) -> f64 {
    if !x.is_finite() || x < -1000.0 {
        return if x > 0.0 { f64::INFINITY } else { 0.0 };
    }
    // floor without std: truncate toward zero, then step down for negatives.
    let t = x as i64;
    let i = if (t as f64) > x { t - 1 } else { t } as f64;
    let f = (x - i) * core::f64::consts::LN_2;
    let (mut term, mut sum, mut k) = (1.0f64, 1.0f64, 1.0f64);
    while term > 1e-18 {
        term *= f / k;
        sum += term;
        k += 1.0;
    }
    sum * f64::from_bits(((i as i64 + 1023) as u64) << 52)
}

/// Bits one query buys inside the Johnson radius: `-log2(√ρ (1 + 1/2m))`.
pub fn query_bits_each(p: &Params) -> f64 {
    p.rate_bits as f64 / 2.0 - log2(1.0 + 1.0 / (2 * p.m) as f64)
}

impl Report {
    pub fn of(p: &Params) -> Report {
        let f = p.field_bits();
        let line = line_bits(p);
        let radix = 1u64 << p.fold_log;
        let composition = f - log2(p.constraints.max(1) as f64);
        let degree = (p.max_degree.max(1) as f64) * (1u64 << p.log_trace) as f64;
        let out_of_domain = f - log2(degree);
        let deep = line + p.deep_grind as f64 - log2(p.deep_lines.max(1) as f64);
        let fold = line - log2((radix - 1) as f64) + p.commit_grind as f64;
        let query = p.queries as f64 * query_bits_each(p) + p.query_credit() as f64;
        let rounds = [
            (composition, Round::Composition),
            (out_of_domain, Round::OutOfDomain),
            (deep, Round::Deep),
            (fold, Round::Fold),
            (query, Round::Query),
        ];
        let (provable, weakest) =
            rounds.into_iter().fold(
                (f64::INFINITY, Round::Query),
                |a, b| if b.0 < a.0 { b } else { a },
            );
        let folds = p.folds();
        let sum = [composition, out_of_domain, deep, query]
            .iter()
            .fold(folds as f64 * exp2(-fold), |acc, &b| acc + exp2(-b));
        let total = -log2(sum);
        let capacity = (p.queries * p.rate_bits + p.query_credit()) as f64;
        let conjectured = capacity.min(f - p.log_domain as f64 + p.commit_grind as f64);
        Report {
            composition,
            out_of_domain,
            deep,
            fold,
            query,
            provable,
            weakest,
            folds,
            total,
            capacity,
            conjectured,
        }
    }
}
