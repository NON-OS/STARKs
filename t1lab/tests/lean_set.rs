// NONOS Operating System (AGPL-3.0-or-later)

//! Lean is the source of the T1 set: `lean/Shield/T1.lean` names the
//! parameters its proven bits are summed for. The prover and every verifier
//! read `stark8::stark::T1` and the shape of the T1 transfer, so each must
//! equal what Lean names, or the proven bits are for another set.

use air8::shield::{air::TransferAir, fixture::example};
use stark8::air::Air;
use stark8::stark::T1;
use stark8::wire::Shape;

const LEAN: &str = include_str!("../../lean/Shield/T1.lean");

/// The value of `def name : Nat := v` in the Lean file.
fn nat(name: &str) -> u64 {
    let head = format!("def {name} : Nat := ");
    let line = LEAN.lines().find(|l| l.starts_with(&head));
    let v = line.unwrap_or_else(|| panic!("T1.lean names no {name}"));
    v[head.len()..].trim().parse().expect("a number")
}

/// The bits and chunks of `def name : Grind := ⟨bits, chunks⟩`.
fn grind(name: &str) -> (u32, u32) {
    let head = format!("def {name} : Grind := ⟨");
    let line = LEAN.lines().find(|l| l.starts_with(&head));
    let v = line.unwrap_or_else(|| panic!("T1.lean names no grind {name}"));
    let body = v[head.len()..].trim_end().trim_end_matches('⟩');
    let mut it = body.split(',').map(|x| x.trim().parse().expect("a number"));
    (it.next().expect("bits"), it.next().expect("chunks"))
}

#[test]
fn the_rust_set_is_the_lean_set() {
    assert_eq!(T1.log_blowup as u64, nat("logBlowup"));
    assert_eq!(T1.queries as u64, nat("queries"));
    assert_eq!(T1.final_log as u64, nat("finalLog"));
    // Format 8 searches every grind as one nonce: Lean credits it in full.
    assert_eq!(grind("query"), (T1.query_grind, 0));
    assert_eq!(grind("commit"), (T1.commit_grind, 0));
    assert_eq!(grind("deep"), (T1.deep_grind, 0));
}

#[test]
fn the_transfer_has_the_lean_shape() {
    let air = TransferAir::new(&example().words()).expect("words");
    let s = Shape::of(&air, &T1).expect("a shape");
    assert_eq!(air.log_rows() as u64, nat("logRows"));
    assert_eq!(air.max_degree() as u64, nat("maxDegree"));
    assert_eq!(s.log_l as u64, nat("logDomain"));
    assert_eq!(s.folds as u64, nat("folds"));
    assert_eq!(air.constraints() as u64, nat("transitions"));
    assert_eq!(air.row_constraints().len() as u64, nat("rowRules"));
    assert_eq!(air.boundaries().len() as u64, nat("boundaries"));
}
