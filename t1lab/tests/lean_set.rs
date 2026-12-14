// NONOS Operating System (AGPL-3.0-or-later)

//! Lean is the source of the T1, T2 and format 8 sets: `lean/Shield/T1.lean`,
//! `lean/Shield/T2.lean` and `lean/Shield/Format8.lean` name the parameters
//! their proven bits are summed for. The prover and every verifier read `stark8::stark::T1` and `T2` and
//! the shape of the transfer, so each must equal what Lean names, or the
//! proven bits are for another set.

use air8::shield::{air::TransferAir, fixture::example};
use stark8::air::Air;
use stark8::hash::{Hash, Keccak35};
use stark8::stark::caps::{MAX_CONSTRAINTS, MAX_DEGREE, MAX_LOG_ROWS};
use stark8::stark::{Params, FORMAT8, T1, T2};
use stark8::wire::Shape;

const T1_LEAN: &str = include_str!("../../lean/Shield/T1.lean");
const T2_LEAN: &str = include_str!("../../lean/Shield/T2.lean");
const F8_LEAN: &str = include_str!("../../lean/Shield/Format8.lean");

/// The value of `def name : Nat := v` in a Lean file.
fn nat(lean: &str, name: &str) -> u64 {
    let head = format!("def {name} : Nat := ");
    let line = lean.lines().find(|l| l.starts_with(&head));
    let v = line.unwrap_or_else(|| panic!("the Lean set names no {name}"));
    v[head.len()..].trim().parse().expect("a number")
}

/// The bits and chunks of `def name : <Grind> := ⟨bits, chunks⟩`.
fn grind(lean: &str, name: &str) -> (u32, u32) {
    let head = format!("def {name} : ");
    let line = lean
        .lines()
        .find(|l| l.starts_with(&head) && l.contains("Grind := ⟨"));
    let v = line.unwrap_or_else(|| panic!("the Lean set names no grind {name}"));
    let body = v
        .split('⟨')
        .nth(1)
        .expect("a grind")
        .trim_end()
        .trim_end_matches('⟩');
    let mut it = body.split(',').map(|x| x.trim().parse().expect("a number"));
    (it.next().expect("bits"), it.next().expect("chunks"))
}

fn set_is_lean(lean: &str, p: &Params) {
    assert_eq!(p.log_blowup as u64, nat(lean, "logBlowup"));
    assert_eq!(p.queries as u64, nat(lean, "queries"));
    assert_eq!(p.final_log as u64, nat(lean, "finalLog"));
    // Format 8 searches every grind as one nonce: Lean credits it in full.
    assert_eq!(grind(lean, "query"), (p.query_grind, 0));
    assert_eq!(grind(lean, "commit"), (p.commit_grind, 0));
    assert_eq!(grind(lean, "deep"), (p.deep_grind, 0));
}

fn shape_is_lean(lean: &str, p: &Params) {
    let air = TransferAir::new(&example().words()).expect("words");
    let s = Shape::of(&air, p).expect("a shape");
    assert_eq!(air.log_rows() as u64, nat(lean, "logRows"));
    assert_eq!(air.max_degree() as u64, nat(lean, "maxDegree"));
    assert_eq!(s.log_l as u64, nat(lean, "logDomain"));
    assert_eq!(s.folds as u64, nat(lean, "folds"));
    assert_eq!(air.constraints() as u64, nat(lean, "transitions"));
    assert_eq!(air.row_constraints().len() as u64, nat(lean, "rowRules"));
    assert_eq!(air.boundaries().len() as u64, nat(lean, "boundaries"));
}

#[test]
fn the_rust_set_is_the_lean_set() {
    set_is_lean(T1_LEAN, &T1);
    set_is_lean(T2_LEAN, &T2);
    set_is_lean(F8_LEAN, &FORMAT8);
    assert!(T1.pair_gammas && T2.pair_gammas && FORMAT8.pair_gammas);
    assert_eq!(MAX_LOG_ROWS as u64, nat(F8_LEAN, "maxLogRows"));
    assert_eq!(MAX_DEGREE as u64, nat(F8_LEAN, "maxDegree"));
    assert_eq!(MAX_CONSTRAINTS as u64, nat(F8_LEAN, "maxConstraints"));
}

#[test]
fn the_transfer_has_the_lean_shape() {
    shape_is_lean(T1_LEAN, &T1);
    shape_is_lean(T2_LEAN, &T2);
}

/// T2 proves 140 bits only with a 280-bit hash and transcript state.
#[test]
fn the_t2_hash_has_the_lean_width() {
    assert_eq!(Keccak35::DIGEST_BYTES as u64, nat(T2_LEAN, "digestBytes"));
    assert_eq!(
        core::mem::size_of::<stark8::merkle::Digest>() as u64,
        nat(T2_LEAN, "stateBytes")
    );
}
