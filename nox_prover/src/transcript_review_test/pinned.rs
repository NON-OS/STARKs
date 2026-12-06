// NONOS Operating System (AGPL-3.0-or-later)
//! The pinned format 7 transfer proofs: their shape identities, their
//! acceptance, and the replays that must refuse them.

use super::*;

/// The format 7 counterpart of `both_identities_are_pinned_for_the_shipped_point`:
/// the three shape identities at the launch circuit, as spec/transfer/MANIFEST.md
/// records them. A change here moves the verifier constants with it.
#[test]
fn the_three_shape_identities_are_pinned() {
    let words = vec![Fp::from_u64(0); 36];
    let air = join_split_shape(TREE_DEPTH, &words);
    let pinned = [
        "add18dbb2dba8c5426d79bca1187f6c5221a5e86108cc49ce0909d958bb5a80a",
        "7ad145c3e095bb83fb9841d0ccf3556a3349d1cf551328166770725c88f5ae44",
        "94ef16ef21b538d3e4fa340ddfea9a1ddc9afbb80c725374eaa739902e37079b",
    ];
    for ((id, q, g), want) in QUERY_SHAPES.iter().zip(pinned) {
        let p = ParamSet::of(&air, *q, *g, direct::EXTRA_BLOWUP_BITS);
        assert_eq!(hex(&p.id()), want, "shape {id}");
    }
}

fn pinned_root() -> [u8; 32] {
    let m = std::fs::read_to_string(format!("{SPEC}/MANIFEST.md")).expect("manifest");
    let r = m
        .split("Periodic root: `")
        .nth(1)
        .and_then(|s| s.get(..64))
        .expect("root");
    core::array::from_fn(|i| u8::from_str_radix(&r[2 * i..2 * i + 2], 16).expect("hex"))
}

fn words_u64(dir: &str) -> Vec<u64> {
    publics(dir).iter().map(|v| v.to_u64()).collect()
}

/// The wallet-side verify takes all four pinned transfer proofs, each at the shape
/// its header names, under the pinned periodic root.
#[test]
fn nox_prover_verifies_the_four_pinned_transfer_proofs() {
    assert_eq!(
        crate::api::PERIODIC_ROOT,
        pinned_root(),
        "the pinned root is the manifest's"
    );
    for name in [
        "transfer-eth-shape1",
        "transfer-eth-shape2",
        "transfer-eth-shape3",
        "withdraw-capped-shape1",
    ] {
        let dir = format!("{SPEC}/{name}");
        let bytes = std::fs::read(format!("{dir}/proof.bin")).expect("proof");
        crate::api::verify_shared_under(&bytes, &words_u64(&dir), &pinned_root())
            .unwrap_or_else(|e| panic!("{name}: {e:?}"));
    }
}

/// The replay behind the rank certificate and the emitters refuses a proof
/// whose DEEP nonce does not meet its grind, instead of carrying on.
#[test]
fn a_bad_deep_nonce_ends_the_replay() {
    use stark_proofs::crypto::stark::air::replay_pre::replay_comp_z_pre;
    let dir = format!("{SPEC}/transfer-eth-shape1");
    let words = publics(&dir);
    let (_, q, g) = QUERY_SHAPES[0];
    let air = join_split_shape(TREE_DEPTH, &words);
    let params = ParamSet::of(&air, q, g, direct::EXTRA_BLOWUP_BITS);
    let bytes = std::fs::read(format!("{dir}/proof.bin")).expect("proof");
    let (skel, _) = deserialize_rounds_shared(&bytes, &params).expect("parses");
    let replay = |nonce: u64| {
        let mut a = join_split_shape(TREE_DEPTH, &words);
        let mut s = skel.clone();
        s.pre.deep_nonce = nonce;
        replay_comp_z_pre(
            &mut a,
            &s.pre,
            Some(&s.perm_root),
            direct::EXTRA_BLOWUP_BITS,
            &words,
        )
        .map(|_| ())
    };
    assert_eq!(
        replay(skel.pre.deep_nonce),
        Ok(()),
        "the honest proof replays"
    );
    // Of the next 64 nonces, those that miss the 19-bit grind are refused.
    let missed: Vec<_> = (1..64u64)
        .map(|d| replay(skel.pre.deep_nonce.wrapping_add(d)))
        .filter(|r| r.is_err())
        .collect();
    assert!(!missed.is_empty());
    assert!(missed
        .iter()
        .all(|r| *r == Err("the DEEP nonce does not meet its grind")));
}

/// A proof carrying one query fewer than its shape is refused: the verifier
/// takes the query count from its own parameters, not from the proof. So is
/// the whole proof under either other shape's parameters.
#[test]
fn a_proof_with_another_query_count_is_refused() {
    let dir = format!("{SPEC}/transfer-eth-shape1");
    let words = publics(&dir);
    let (_, q, g) = QUERY_SHAPES[0];
    let air = join_split_shape(TREE_DEPTH, &words);
    let params = ParamSet::of(&air, q, g, direct::EXTRA_BLOWUP_BITS);
    let bytes = std::fs::read(format!("{dir}/proof.bin")).expect("proof");
    let (mut skel, streams) = deserialize_rounds_shared(&bytes, &params).expect("parses");
    skel.pre.proof.fri.queries.pop();
    skel.pre.proof.queries.pop();
    skel.pre.openings.pop();
    skel.perm_paths.pop();
    let root = pinned_root();
    let v = join_split_shape(TREE_DEPTH, &words);
    assert!(stark_verify_ext_rounds_shared_why(
        v,
        &skel,
        &streams,
        q,
        g,
        direct::EXTRA_BLOWUP_BITS,
        &root,
        &words
    )
    .is_err());
    let (skel, streams) = deserialize_rounds_shared(&bytes, &params).expect("parses");
    for (_, q2, g2) in &QUERY_SHAPES[1..] {
        let v = join_split_shape(TREE_DEPTH, &words);
        assert!(stark_verify_ext_rounds_shared_why(
            v,
            &skel,
            &streams,
            *q2,
            *g2,
            direct::EXTRA_BLOWUP_BITS,
            &root,
            &words
        )
        .is_err());
    }
}
