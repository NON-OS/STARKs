// NONOS Operating System (AGPL-3.0-or-later)
//! WHIR beside FRI on one polynomial of the transfer's proximity test:
//! degree below 2^m on a domain 2^b times larger, both at 100 summed bits at
//! the Johnson radius, 25-byte digests, salted leaves, one multiproof a tree.
//!
//!     whir_row <m> <log_blowup> <k> <rounds> <fold_grind> <fri_queries>
//!
//! WHIR's queries per round are the fewest that bring its summed error to
//! 100 bits (grind 24 before round 0's queries, 20 after); every round's term
//! is printed. FRI is format 8's radix-8 FRI with the given queries.

use stark8::fp::Fp;
use stark8::fp3::Fp3;
use stark8::hash::Keccak25;
use stark8::stark::salt::Salts;
use stark8::transcript::Transcript;
use std::time::Instant;
use t1lab::whir::{prove::prove, sound::report, verify::verify, Params};

fn plan(mut p: Params, mm: f64) -> Params {
    p.queries = vec![1; p.rounds];
    while report(&p, mm).1 < 100.0 {
        let (terms, _) = report(&p, mm);
        let worst = (0..p.rounds)
            .max_by(|&a, &b| {
                let e = |i: usize| {
                    terms
                        .iter()
                        .find(|t| t.0 == format!("round {i} queries"))
                        .map_or(0.0, |t| t.1)
                };
                e(a).total_cmp(&e(b))
            })
            .unwrap_or(0);
        p.queries[worst] += 1;
    }
    p
}

fn main() {
    let a: Vec<usize> = std::env::args()
        .skip(1)
        .map(|s| s.parse().expect("a number"))
        .collect();
    assert_eq!(a.len(), 6, "see the header for the arguments");
    let (m, b, k, rounds) = (a[0], a[1] as u32, a[2], a[3]);
    let base = Params {
        m,
        log_blowup: b,
        k,
        rounds,
        queries: vec![],
        query_grind: (0..rounds).map(|i| if i == 0 { 24 } else { 20 }).collect(),
        fold_grind: a[4] as u32,
    };
    let p = (3..=64)
        .map(|mm| (mm, plan(base.clone(), mm as f64)))
        .min_by_key(|(_, p)| p.queries.iter().sum::<usize>())
        .map(|(mm, p)| {
            println!("johnson m = {mm}");
            (mm, p)
        })
        .unwrap();
    let (mm, p) = p;
    let c: Vec<Fp3> = (0..1u64 << m)
        .map(|i| Fp3::new(Fp::new(i * 7 + 1), Fp::new(i * i + 3), Fp::new(9 ^ i)))
        .collect();
    let t0 = Instant::now();
    let proof = prove(&c, &p, &mut Transcript::new(b"whir row"), b"e");
    let ws = t0.elapsed().as_secs_f64();
    verify(&proof, &p, &mut Transcript::new(b"whir row")).expect("verifies");
    let (terms, bits) = report(&p, mm as f64);
    for (n, e) in &terms {
        println!("  {n}: 2^{e:.1}");
    }
    println!("WHIR k={k} rounds={rounds} queries={:?} final={} bytes={} summed={bits:.2} prove_s={ws:.2}", p.queries, 1 << p.final_vars(), proof.bytes(&p));
    // FRI on the same polynomial's evaluations, as format 8 commits layer 0.
    let n = 1usize << (m as u32 + b);
    let cols: Vec<Vec<Fp>> = (0..3)
        .map(|j| {
            let mut v: Vec<Fp> = c.iter().map(|x| x.c[j]).collect();
            v.resize(n, Fp::ZERO);
            stark8::ntt::coset_evals(&v, Fp::GENERATOR, n)
        })
        .collect();
    let evals: Vec<Fp3> = (0..n)
        .map(|i| Fp3::new(cols[0][i], cols[1][i], cols[2][i]))
        .collect();
    let fp = stark8::fri::Params {
        log_n: m as u32 + b,
        rate_bits: b,
        final_log: 3,
        queries: a[5],
        commit_grind: 20,
        query_grind: 24,
        log_arity: 1,
    };
    let t1 = Instant::now();
    let (fri, pos) = stark8::fri::prove_with::<Keccak25>(
        evals,
        Fp::GENERATOR,
        &fp,
        &mut Transcript::new(b"fri row"),
        &Salts::new(b"e"),
    );
    let fs = t1.elapsed().as_secs_f64();
    let mut bytes = 25 * fri.roots.len() + 8 * fri.commit_nonces.len() + 24 * fri.last.len() + 8;
    let mut idx = pos.clone();
    for l in 0..fri.roots.len() {
        let depth = fp.log_n - 3 * (l as u32 + 1);
        idx = idx.iter().map(|&i| i & ((1 << depth) - 1)).collect();
        bytes += stark8::multiproof::distinct(&idx).len() * (16 + 192)
            + 25 * stark8::multiproof::len(&idx, depth);
    }
    println!(
        "FRI radix 8 queries={} layers={} last={} bytes={bytes} prove_s={fs:.2}",
        a[5],
        fri.roots.len(),
        fri.last.len()
    );
}
