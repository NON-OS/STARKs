// NONOS Operating System (AGPL-3.0-or-later)
//! The transfer pinned proofs (stark_proofs/docs/17): the pinned transfer in the three accepted
//! query shapes, and a withdrawal whose fee is within the pool's cap, each
//! proved on the format 7 transcript, verified from its format 7 bytes, and given a
//! rank certificate. Written to `spec/transfer/` with a manifest.
//!
//! The `not_before` build writes its own set to `spec/not-before/`: the same
//! requests with word 36 set to `NB_T`, and the withdrawal at the pool's flat
//! fee rather than the old 0.5% cap, which the pool's amount policy refuses.
//! The `claim` build writes `spec/claim/`: the same requests, words 36 and 37
//! the inputs' limb sums, which the prover computes and no request carries.
//!
//!     cargo test --release -p nox_prover --features fri8,parallel -- \
//!         transfer_emit --ignored --nocapture
#![cfg(feature = "fri8")]

use stark_proofs::crypto::stark::air::{
    domain_params_blown, share_paths, stark_prove_ext_rounds, stark_verify_ext_rounds_positions,
    stark_verify_ext_rounds_shared_why,
};
use stark_proofs::crypto::stark::field::Fp;
use stark_proofs::crypto::stark::fri::FRI_FOLD_LOG;
use stark_proofs::crypto::stark::fri_ext::QUERY_SHAPES;
use stark_proofs::crypto::stark::hash::keccak256;
use stark_proofs::host::{build_parts_with, Entropy};
use stark_proofs::proof_wire::{
    deserialize_rounds_shared, serialize_rounds, serialize_rounds_shared, ParamSet,
};
use stark_proofs::recursion_assembly::inner::{hasher, hide_at};
use stark_proofs::shield::batch::assemble;
use stark_proofs::shield::join::{join_split_shape, JoinSplit};
use stark_proofs::shield::member::TREE_DEPTH;
use stark_proofs::shield_params::direct;
use stark_proofs::zk_rank::check_fri_rank_shape;

mod prove;
mod requests;

use prove::*;
use requests::*;

#[test]
#[ignore = "release tier: proves the transfer pinned proofs"]
fn transfer_emit() {
    let tdir = format!("{SPEC}/wallet-vectors/transfer-eth");
    let wdir = format!("{SPEC}/wallet-vectors/withdraw-eth");
    let ent = |dir: &str| -> Vec<u8> {
        let h = read(dir, "entropy.hex");
        let h = h.trim();
        (0..h.len() / 2)
            .map(|i| u8::from_str_radix(&h[2 * i..2 * i + 2], 16).expect("hex"))
            .collect()
    };
    let mut out = Vec::new();
    for s in QUERY_SHAPES {
        let e = prove_one(
            "transfer-eth",
            &this_build(read(&tdir, "request.json")),
            &read(&tdir, "seed.json"),
            &ent(&tdir),
            s,
        );
        println!(
            "{} shape {} q {} grind {}: {} bytes, {:.1} s",
            e.name, e.shape, e.q, e.grind, e.bytes, e.secs
        );
        out.push(e);
    }
    let wname = if FLAT {
        "withdraw-flat"
    } else {
        "withdraw-capped"
    };
    let e = prove_one(
        wname,
        &this_build(withdraw_capped_request()),
        &read(&wdir, "seed.json"),
        &ent(&wdir),
        QUERY_SHAPES[0],
    );
    println!(
        "{} shape {}: {} bytes, {:.1} s",
        e.name, e.shape, e.bytes, e.secs
    );
    out.push(e);

    // A withdrawal the live pool's amount policy accepts: 1e16 wei, the
    // smallest standard ETH amount, at the flat fee.
    if FLAT {
        let (request, seed) = withdraw_live();
        let e = prove_one(
            "withdraw-live",
            &this_build(request),
            &seed,
            &ent(&wdir),
            QUERY_SHAPES[0],
        );
        println!(
            "{} shape {}: {} bytes, {:.1} s",
            e.name, e.shape, e.bytes, e.secs
        );
        out.push(e);
    }

    let title = if cfg!(feature = "claim") {
        format!("# claim pinned proofs\n\nThe 38-word statement: words 36 and 37 the two input notes' limb sums, the total `lo + hi * 2^32`. Withdrawals at the flat fee {FLAT_FEE} wei. ")
    } else if cfg!(feature = "not_before") {
        format!("# not_before pinned proofs\n\nThe 37-word statement, word 36 `not_before` = {NB_T} on the 600-second grid, withdrawal at the flat fee {FLAT_FEE} wei. ")
    } else {
        String::from("# Transfer pinned proofs\n\n")
    };
    let mut m = title + &String::from("The format 7 transcript (stark_proofs/docs/17), format 7, 32-byte digests, radix 8, periodic overlay, the checkpoint rule. Each proof was verified from its format 7 bytes, refused under another shape's parameters, and given a rank certificate.\n\n| proof | shape | queries | grind | bytes | keccak256 | parameter id | DEEP nonce | rank | prove s |\n|---|---|---|---|---|---|---|---|---|---|\n");
    for e in &out {
        m.push_str(&format!(
            "| {}-shape{} | {} | {} | {} | {} | `{}` | `{}` | {} | {} | {:.1} |\n",
            e.name,
            e.shape,
            e.shape,
            e.q,
            e.grind,
            e.bytes,
            e.sha,
            e.params,
            e.deep_nonce,
            e.rank,
            e.secs
        ));
    }
    m.push_str(&format!("\nPeriodic root: `{}`\n", out[0].periodic_root));
    assert!(
        out.iter().all(|e| e.periodic_root == out[0].periodic_root),
        "one circuit, one periodic root"
    );
    std::fs::write(format!("{SPEC}/{OUT}/MANIFEST.md"), m).expect("manifest");
}
