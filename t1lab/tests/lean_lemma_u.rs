// NONOS Operating System (AGPL-3.0-or-later)

//! The Lemma U chain in `lean/Shield/LemmaU` proves zero knowledge for
//! constants it takes as given: the field, the cubic extension, the trace
//! generator, the margin, the FRI degree bound and the mask columns.
//! `lean/Shield/LemmaU/Consts.lean` names each one and ties it to the
//! Lean object the proofs use; this test reads the same names and compares
//! them with the values the stark8 code runs on.

use air8::shield::{air::TransferAir, fixture::example};
use stark8::air::Air;
use stark8::fp::{Fp, P};
use stark8::fp3::Fp3;
use stark8::stark::{compose, domain::Domains, zk, T1};

const CONSTS: &str = include_str!("../../lean/Shield/LemmaU/Consts.lean");

/// The value of `def name : Nat := v` in Consts.lean.
fn nat(name: &str) -> u64 {
    let head = format!("def {name} : Nat := ");
    let line = CONSTS.lines().find(|l| l.starts_with(&head));
    let v = line.unwrap_or_else(|| panic!("Consts.lean names no {name}"));
    v[head.len()..].trim().parse().expect("a number")
}

fn t1_domains() -> (TransferAir, Domains) {
    let air = TransferAir::new(&example().words()).expect("words");
    let d = Domains::new(
        air.log_rows(),
        air.max_degree(),
        T1.log_blowup,
        T1.queries,
        T1.zk_margin,
    );
    (air, d.expect("T1 domains"))
}

#[test]
fn the_field_is_the_lean_field() {
    assert_eq!(P, nat("prime"));
    // F_p^3 = F_p[t]/(t^3 - r): t^3 is r.
    let t = Fp3::new(Fp::ZERO, Fp::ONE, Fp::ZERO);
    let r = Fp::new(nat("nonResidue"));
    assert_eq!(t * t * t, Fp3::new(r, Fp::ZERO, Fp::ZERO));
}

#[test]
fn the_trace_generator_is_the_lean_g() {
    let (air, d) = t1_domains();
    assert_eq!(Fp::GENERATOR, Fp::new(nat("witness")));
    assert_eq!(air.log_rows() as u64, nat("logOrder"));
    let g = d.g();
    assert_eq!(g, Fp::new(nat("gVal")));
    assert_eq!(g, Fp::root_of_unity(nat("logOrder") as u32));
    // Order exactly 2^logOrder.
    assert_eq!(g.pow(1 << nat("logOrder")), Fp::ONE);
    assert_ne!(g.pow(1 << (nat("logOrder") - 1)), Fp::ONE);
}

#[test]
fn the_margin_is_the_lean_margin() {
    let q = T1.queries;
    assert_eq!(T1.zk_margin as u64, nat("margin"));
    assert_eq!(
        zk::rows(q, T1.zk_margin) as u64,
        2 * q as u64 + nat("margin")
    );
    // z and g z in F_p^3: two points, three base values each.
    assert_eq!(2 * Fp3::ZERO.c.len() as u64, nat("outOfDomain"));
    assert!(zk::rows(q, T1.zk_margin) as u64 > 2 * q as u64 + nat("outOfDomain"));
}

#[test]
fn fri_tests_the_lean_degree_bound() {
    let (air, d) = t1_domains();
    let f = T1.fri(&d);
    assert_eq!(air.log_rows() as u64, nat("logN"));
    assert_eq!(d.n() as u64, 1 << nat("logN"));
    // Layer 0 is tested for degree below 2^(log_n - rate_bits).
    assert_eq!((f.log_n - f.rate_bits) as u64, nat("logN"));
}

#[test]
fn the_mask_is_the_lean_column_count() {
    let g = vec![Fp3::ZERO; 4];
    let cols = compose::as_base_columns(core::slice::from_ref(&g));
    assert_eq!(cols.len() as u64, nat("gCols"));
}
