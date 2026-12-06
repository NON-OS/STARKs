// NONOS Operating System (AGPL-3.0-or-later)
//! WHIR end to end: an honest low-degree polynomial verifies at several
//! shapes; a changed sumcheck message, fiber value, out-of-domain answer or
//! final coefficient is refused.

use stark8::fp::Fp;
use stark8::fp3::Fp3;
use stark8::transcript::Transcript;
use t1lab::whir::{prove::prove, verify::verify, Params};

fn coeffs(m: usize) -> Vec<Fp3> {
    (0..1u64 << m)
        .map(|i| Fp3::new(Fp::new(i * 7 + 1), Fp::new(i * i + 3), Fp::new(99 - i % 5)))
        .collect()
}

fn params(m: usize, k: usize, rounds: usize) -> Params {
    Params {
        m,
        log_blowup: 3,
        k,
        rounds,
        queries: vec![9; rounds],
        query_grind: vec![2; rounds],
        fold_grind: 1,
    }
}

#[test]
fn honest_polynomials_verify_and_tampering_is_refused() {
    for (m, k, rounds) in [(6, 2, 3), (8, 3, 2), (9, 3, 3), (8, 4, 1)] {
        let p = params(m, k, rounds);
        let c = coeffs(m);
        let proof = prove(&c, &p, &mut Transcript::new(b"t"), b"e");
        assert_eq!(
            verify(&proof, &p, &mut Transcript::new(b"t")),
            Ok(()),
            "{m} {k} {rounds}"
        );
        let mut bad = proof.clone();
        bad.rounds[0].sumcheck[0][1] = bad.rounds[0].sumcheck[0][1] + Fp3::ONE;
        assert!(verify(&bad, &p, &mut Transcript::new(b"t")).is_err());
        let mut bad = proof.clone();
        bad.rounds[0].openings[0].values[1] = Fp3::ONE;
        assert!(verify(&bad, &p, &mut Transcript::new(b"t")).is_err());
        let mut bad = proof.clone();
        bad.ood = bad.ood + Fp3::ONE;
        assert!(verify(&bad, &p, &mut Transcript::new(b"t")).is_err());
        let mut bad = proof.clone();
        bad.last[0] = bad.last[0] + Fp3::ONE;
        assert!(verify(&bad, &p, &mut Transcript::new(b"t")).is_err());
    }
}
