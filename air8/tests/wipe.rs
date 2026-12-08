// NONOS Operating System (AGPL-3.0-or-later)

//! The wipes: a trace filled from the user transfer is all zero after
//! `wipe_trace`, and `wipe` (also `check::wipe`) clears the secrets of the
//! witness it is given.

use air8::shield::trace::trace;
use air8::shield::user::transfer;
use air8::shield::wipe::{wipe, wipe_trace};
use stark8::Fp;

#[test]
fn a_trace_is_all_zero_after_wipe_trace() {
    let t = transfer();
    let mut cols = trace(&t.w);
    assert!(cols.iter().flatten().any(|x| *x != Fp::ZERO));
    wipe_trace(&mut cols);
    assert!(cols.iter().flatten().all(|x| *x == Fp::ZERO));
}

#[test]
fn wipe_clears_the_key_blindings_seeds_and_input_values() {
    let mut w = transfer().w;
    wipe(&mut w);
    assert_eq!(w.sk, [Fp::ZERO; 4]);
    for x in &w.inputs {
        assert_eq!((x.r, x.seed, x.v), ([Fp::ZERO; 3], [Fp::ZERO; 4], 0));
    }
}
