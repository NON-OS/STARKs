// NONOS Operating System (AGPL-3.0-or-later)

//! A transfer proof made at the format 8 margin (2q + 2 random rows) but
//! otherwise at T1 has the shape of a T1 proof (the chunks are 8 at both
//! margins) and is refused by T1: its transcript diverges at the first
//! draw, because the T1 identity names the margin of 7.

use air8::shield::{air::TransferAir, fixture::example, trace::trace};
use stark8::hash::Keccak25;
use stark8::stark::{prove_with, replay::checkpoints, verify_with, Params, Refusal, T1};

#[test]
fn a_proof_at_the_old_margin_is_refused_from_the_first_draw() {
    let w = example();
    let air = TransferAir::new(&w.words()).expect("words");
    let old = Params { zk_margin: 2, ..T1 };
    let proof = prove_with::<Keccak25, _>(&air, &trace(&w), &old, b"old margin").expect("proves");
    assert_eq!(verify_with::<Keccak25, _>(&air, &proof, &old), Ok(()));
    let r = verify_with::<Keccak25, _>(&air, &proof, &T1);
    assert!(
        matches!(r, Err(Refusal::Grind | Refusal::OutOfDomain)),
        "{r:?}"
    );
    let at = |p: &Params| checkpoints::<Keccak25, _>(&air, &proof, p).expect("a shape");
    let (a, b) = (at(&old), at(&T1));
    let first = |s: &str| s.lines().next().map(str::to_owned);
    assert_ne!(first(&a), first(&b), "the first draw is the same");
}
