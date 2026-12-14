// NONOS Operating System (AGPL-3.0-or-later)
//! Prints every named point's rounds, then the fewest queries that clear the
//! binding floors for a given field and shape.
//!
//!     soundness                       the named points
//!     soundness search <p> <k> <log_trace> <max_degree> <fold_log> <grind>

use stark_params::points::{meets_targets, FORMAT8, NAMED};
use stark_params::transfer::SETS;
use stark_params::{Params, Report};

fn row(name: &str, p: &Params) {
    let r = Report::of(p);
    println!(
        "| {name} | {} | 2^{} | 2^-{} | {} | {}/{}/{} | {:.1} | {:.1} | {:.1} | {:.1} ×{} | {:.1} | {:.1} ({:?}) | {:.2} | {:.1} | {} |",
        p.ext_degree, p.log_domain, p.rate_bits, p.queries, p.query_grind, p.commit_grind,
        p.deep_grind, r.composition, r.out_of_domain, r.deep, r.fold, r.folds, r.query, r.provable,
        r.weakest, r.total, r.conjectured, if meets_targets(p) { "yes" } else { "no" }
    );
}

fn arg(a: &[String], i: usize) -> u64 {
    a.get(i).and_then(|s| s.parse().ok()).unwrap_or_else(|| {
        eprintln!("usage: soundness search <p> <k> <log_trace> <max_degree> <fold_log> <grind>");
        std::process::exit(2)
    })
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    println!("| point | k | N | ρ | q | grinds q/fold/deep | comp | ood | deep | fold ×layers | query | weakest round | summed (Johnson, BCIKS20) | capacity heuristic (not a security level) | ≥100 summed, margin 128 |");
    println!("|---|---:|---|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---|");
    if a.get(1).map(String::as_str) != Some("search") {
        for (name, p) in NAMED {
            row(name, &p);
        }
        row("format 8, at its caps", &FORMAT8);
        for (name, p) in SETS {
            row(name, &p);
        }
        return;
    }
    let (modulus, k, lt, d, fl, g) = (
        arg(&a, 2),
        arg(&a, 3) as u32,
        arg(&a, 4) as u32,
        arg(&a, 5) as u32,
        arg(&a, 6) as u32,
        arg(&a, 7) as u32,
    );
    let deg_log = 32 - (d.max(2) - 1).leading_zeros();
    for rate_bits in 1..=8 {
        let base = Params {
            modulus,
            ext_degree: k,
            log_domain: lt + deg_log + rate_bits,
            rate_bits,
            fold_log: fl,
            queries: 1,
            query_grind: g,
            query_chunks_log: 0,
            commit_grind: g,
            deep_grind: g,
            deep_lines: 2,
            log_trace: lt,
            max_degree: d,
            constraints: 1024,
            final_log: 3,
            m: 3,
        };
        if let Some((p, _)) = (1..=400)
            .map(|q| Params { queries: q, ..base }.best_m())
            .find(|(p, _)| meets_targets(p))
        {
            row(&format!("search m={}", p.m), &p);
        }
    }
}
