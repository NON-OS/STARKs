// NONOS Operating System (AGPL-3.0-or-later)

//! The transfer sets at the sums docs/03-soundness.md states and Lean proves
//! (`Shield.T1.t1_summed_bits`, `Shield.T2.t2_summed_bits`).

use stark_params::transfer::{T1, T2};
use stark_params::Report;

#[test]
fn t1_sums_to_100_24_bits() {
    let t = Report::of(&T1).total;
    assert!((100.2..100.3).contains(&t), "{t}");
}

#[test]
fn t2_sums_to_141_4_bits() {
    let t = Report::of(&T2).total;
    assert!((141.4..141.5).contains(&t), "{t}");
}
