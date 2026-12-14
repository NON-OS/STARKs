// NONOS Operating System (AGPL-3.0-or-later)
//! The fewest queries that give a set 100 summed bits on a measuring
//! circuit, by the soundness calculator:
//!
//!     t1_plan <log_blowup> <query_grind> <commit_grind> <deep_grind> <final_log> [attest|transfer]
//!
//! Prints `queries=<q> summed=<bits> capacity_heuristic=<bits>` (the summed
//! figure under BCIKS20's Johnson radius; the heuristic is not a security
//! level, its conjecture being disproved).

use stark8::stark::{Params, T1};

fn main() {
    let a: Vec<String> = std::env::args().skip(1).collect();
    assert!(
        a.len() == 5 || a.len() == 6,
        "see the header for the arguments"
    );
    let n = |i: usize| a[i].parse::<u32>().expect("a number");
    let transfer = a.get(5).is_some_and(|c| c == "transfer");
    for q in 1..200 {
        let p = Params {
            log_blowup: n(0),
            queries: q,
            query_grind: n(1),
            commit_grind: n(2),
            deep_grind: n(3),
            final_log: n(4),
            log_arity: 1,
            zk_margin: T1.zk_margin,
            pair_gammas: false,
        };
        let calc = if transfer {
            t1lab::calc_of(&t1lab::fixture::transfer().0, &p)
        } else {
            t1lab::calc_of(&t1lab::fixture::attestation().0, &p)
        };
        let (_, r) = calc.best_m();
        if r.total >= 100.0 {
            println!(
                "queries={q} summed={:.2} capacity_heuristic={:.1}",
                r.total, r.conjectured
            );
            return;
        }
    }
    println!("queries=none");
}
