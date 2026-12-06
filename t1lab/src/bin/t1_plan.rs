// NONOS Operating System (AGPL-3.0-or-later)
//! The fewest queries that give a set 100 summed bits on the measuring
//! circuit, by the soundness calculator:
//!
//!     t1_plan <log_blowup> <query_grind> <commit_grind> <deep_grind> <final_log>
//!
//! Prints `queries=<q> summed=<bits> conjectured=<bits>`.

fn main() {
    let a: Vec<u32> = std::env::args()
        .skip(1)
        .map(|s| s.parse().expect("a number"))
        .collect();
    assert_eq!(a.len(), 5, "see the header for the arguments");
    for q in 1..200 {
        let p = stark_params::Params {
            modulus: stark8::fp::P,
            ext_degree: 3,
            log_domain: air8::attest::LOG_ROWS + a[0],
            rate_bits: a[0],
            fold_log: stark8::fri::FOLD_LOG,
            queries: q,
            query_grind: a[1],
            commit_grind: a[2],
            deep_grind: a[3],
            log_trace: air8::attest::LOG_ROWS,
            max_degree: 9,
            constraints: 22,
            final_log: a[4],
            m: 64,
        };
        let (_, r) = p.best_m();
        if r.total >= 100.0 {
            println!(
                "queries={q} summed={:.2} conjectured={:.1}",
                r.total, r.conjectured
            );
            return;
        }
    }
    println!("queries=none");
}
