// NONOS Operating System (AGPL-3.0-or-later)
//! One pinned proof: proved, verified from its bytes, given a rank
//! certificate, and summarised for the manifest.

use super::*;

pub(super) struct Emitted {
    pub(super) name: String,
    pub(super) shape: u8,
    pub(super) q: usize,
    pub(super) grind: u32,
    pub(super) bytes: usize,
    pub(super) sha: String,
    pub(super) params: String,
    pub(super) periodic_root: String,
    pub(super) deep_nonce: u64,
    pub(super) rank: String,
    pub(super) secs: f64,
}

pub(super) fn prove_one(
    name: &str,
    request: &str,
    seed: &str,
    entropy: &[u8],
    shape: (u8, usize, u32),
) -> Emitted {
    let (id, q, grind) = shape;
    let extra = direct::EXTRA_BLOWUP_BITS;
    let start = std::time::Instant::now();
    let stream = crate::hedge::hedge(entropy, seed, request).expect("entropy");
    let mut e = Entropy::new(&stream);
    let (parts, _) = {
        let mut w = |n: usize| e.words(n);
        build_parts_with(request, seed, &mut w).expect("the request builds")
    };
    let mut b = assemble(vec![parts.parts]);
    let intent = b.intents.pop().expect("one statement");
    let mut js = JoinSplit {
        wired: b.wired,
        witness: b.witness,
        intent,
    };
    let h = hasher();
    let w = e.words(4).expect("entropy");
    let blind = hide_at(
        &h,
        &mut js,
        &[w[0], w[1], w[2], w[3]],
        q,
        1usize << FRI_FOLD_LOG,
    );
    let params = ParamSet::of(&js.wired, q, grind, extra);
    let publics = js.intent.clone();
    let mut witness = js.witness;
    let (rounds, tree, _air) = stark_prove_ext_rounds(
        js.wired,
        &mut witness,
        q,
        grind,
        extra,
        &publics,
        None,
        &blind,
    )
    .expect("proves");
    let root = tree.root();
    let secs = start.elapsed().as_secs_f64();

    // Verify in memory, share the paths, write format 7, then verify the bytes.
    let verifier = join_split_shape(TREE_DEPTH, &publics);
    let log_n = domain_params_blown(&verifier, extra).0;
    let positions =
        stark_verify_ext_rounds_positions(verifier, &rounds, q, grind, extra, &root, &publics)
            .expect("the transfer proof verifies");
    let shared = share_paths(&rounds, &positions, log_n).expect("paths share");
    let f7 = serialize_rounds_shared(&rounds, &shared, &params);
    let (skeleton, streams) =
        deserialize_rounds_shared(&f7, &params).expect("format 7 parses back");
    let v = join_split_shape(TREE_DEPTH, &publics);
    stark_verify_ext_rounds_shared_why(v, &skeleton, &streams, q, grind, extra, &root, &publics)
        .expect("the format 7 bytes verify");

    // A shape other than the proof's is refused.
    let (_, oq, og) = QUERY_SHAPES[(QUERY_SHAPES.iter().position(|s| s.0 == id).unwrap() + 1) % 3];
    let v = join_split_shape(TREE_DEPTH, &publics);
    assert!(
        stark_verify_ext_rounds_shared_why(v, &skeleton, &streams, oq, og, extra, &root, &publics)
            .is_err(),
        "another shape's parameters accepted the proof"
    );

    let words: Vec<u64> = publics.iter().map(|v| v.to_u64()).collect();
    let f5 = serialize_rounds(&rounds, &params);
    let r = check_fri_rank_shape(&f5, &words, 3, q, grind).expect("rank check runs");
    assert!(
        r.holds,
        "{name} shape {id}: rank {} of {}",
        r.mask_rank, r.bound
    );

    let dir = format!("{SPEC}/{OUT}/{name}-shape{id}");
    std::fs::create_dir_all(&dir).expect("the pinned set's directory");
    std::fs::write(format!("{dir}/proof.bin"), &f7).expect("write");
    std::fs::write(format!("{dir}/request.json"), request).expect("write");
    let pubs: Vec<String> = words.iter().map(|w| w.to_string()).collect();
    std::fs::write(
        format!("{dir}/publics.json"),
        format!("{{\"publics\": [{}]}}\n", pubs.join(", ")),
    )
    .expect("write");
    let _ = Fp::ZERO;
    Emitted {
        name: name.into(),
        shape: id,
        q,
        grind,
        bytes: f7.len(),
        sha: hex(&keccak256(&f7)),
        params: hex(&params.id()),
        periodic_root: hex(&root),
        deep_nonce: rounds.pre.deep_nonce,
        rank: format!("{} of {}", r.mask_rank, r.bound),
        secs,
    }
}
