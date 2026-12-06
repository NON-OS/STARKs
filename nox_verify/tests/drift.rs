// NONOS Operating System (AGPL-3.0-or-later)

//! A statement that drifted from its program image in any pinned field is
//! refused.

mod common;

#[allow(unused_imports)]
use common::*;
#[allow(unused_imports)]
use nox_verify::statements::{ACTIVITY, ATTEST, CLAIM, NOT_BEFORE, TRANSFER};
#[allow(unused_imports)]
use nox_verify::{verify, Refusal, Statement};

/// A statement whose pin, image or numbers drifted verifies nothing.
#[test]
fn a_drifted_statement_is_refused() {
    let (_, proof, words) = pinned("not-before", "proof.bin").remove(0);

    let mut hash = NOT_BEFORE.program_hash;
    hash[0] ^= 1;
    let wrong_pin = Statement {
        program_hash: hash,
        ..copy(&NOT_BEFORE)
    };
    assert_eq!(verify(&wrong_pin, &proof, &words), Err(Refusal::Image));

    /*
     * The region split is not in the parameter id, so it passes the id check
     * and is refused by the engine, which compares it with the split the proof
     * carries. Width and degree are in the id.
     */
    let mut shape = NOT_BEFORE.shape;
    shape.region_width = 33;
    let wrong_split = Statement {
        shape,
        ..copy(&NOT_BEFORE)
    };
    assert_eq!(verify(&wrong_split, &proof, &words), Err(Refusal::Proof));

    let mut shape = NOT_BEFORE.shape;
    shape.trace_width = 45;
    let wrong_width = Statement {
        shape,
        ..copy(&NOT_BEFORE)
    };
    assert_eq!(verify(&wrong_width, &proof, &words), Err(Refusal::Shape));

    let mut shape = NOT_BEFORE.shape;
    shape.constraint_degree = 7;
    let wrong_degree = Statement {
        shape,
        ..copy(&NOT_BEFORE)
    };
    assert_eq!(verify(&wrong_degree, &proof, &words), Err(Refusal::Shape));

    let mut root = NOT_BEFORE.periodic_root;
    root[31] ^= 1;
    let wrong_root = Statement {
        periodic_root: root,
        ..copy(&NOT_BEFORE)
    };
    assert_eq!(verify(&wrong_root, &proof, &words), Err(Refusal::Proof));
}
