// NONOS Operating System (AGPL-3.0-or-later)
//! Review material for the format 7 transcript: each shape's parameter-identity
//! preimage, and a transcript trace of one pinned proof replayed from its
//! bytes. Needs `stark_proofs/kat` for the trace.
//!
//!     cargo test --release -p nox_prover --features fri8,parallel,kat -- \
//!         transcript_review --ignored --nocapture
#![cfg(all(feature = "fri8", not(any(feature = "not_before", feature = "claim"))))]

use stark_proofs::crypto::stark::air::stark_verify_ext_rounds_shared_why;
use stark_proofs::crypto::stark::field::Fp;
#[cfg(feature = "kat")]
use stark_proofs::crypto::stark::field::P;
use stark_proofs::crypto::stark::fri_ext::QUERY_SHAPES;
use stark_proofs::proof_wire::{deserialize_rounds_shared, ParamSet};
use stark_proofs::shield::join::join_split_shape;
use stark_proofs::shield::member::TREE_DEPTH;
use stark_proofs::shield_params::direct;

mod pinned;

const SPEC: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../spec/transfer");

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

fn publics(dir: &str) -> Vec<Fp> {
    let s = std::fs::read_to_string(format!("{dir}/publics.json")).expect("publics");
    let open = s.find('[').unwrap_or(0) + 1;
    let close = s[open..].find(']').map(|i| open + i).unwrap_or(open);
    s[open..close]
        .split(',')
        .filter_map(|w| w.trim().parse().ok())
        .map(Fp::from_u64)
        .collect()
}

#[cfg(feature = "kat")]
#[test]
#[ignore = "review tier: writes spec/transfer/review"]
fn transcript_review() {
    let out = format!("{SPEC}/review");
    std::fs::create_dir_all(&out).expect("review dir");
    let words = publics(&format!("{SPEC}/transfer-eth-shape1"));
    let air = join_split_shape(TREE_DEPTH, &words);

    let mut md = String::from("# Parameter-identity preimages\n\nLayout: `NOX_PARAMS_V1` (13 bytes), then 13 u32 LE (n_queries, grind_bits, extra_blowup_bits, fri_fold_log, fri_stop_log, digest_bytes, trace_width, n_periodic, log_trace_len, constraint_degree, window_size, num_transition, n_boundary), coset_shift u64 LE, commit_grind_bits u32 LE, grind_chunks u32 LE, then the four v2 u32 LE fields: transcript version 2, DEEP grind 19, draw rule 1, shape id. Identity = keccak256(preimage).\n\n");
    for (id, q, g) in QUERY_SHAPES {
        let p = ParamSet::of(&air, q, g, direct::EXTRA_BLOWUP_BITS);
        let pre = p.preimage();
        md.push_str(&format!("## shape {id}: {q} queries, {g}-bit grind\n\n- preimage ({} bytes): `{}`\n- identity: `{}`\n- fields: {:?}\n\n", pre.len(), hex(&pre), hex(&p.id()), p));
    }
    std::fs::write(format!("{out}/PARAMS.md"), md).expect("write");

    // Trace: replay the shape 1 proof from its bytes, recording every operation.
    let (_, q, g) = QUERY_SHAPES[0];
    let params = ParamSet::of(&air, q, g, direct::EXTRA_BLOWUP_BITS);
    let bytes = std::fs::read(format!("{SPEC}/transfer-eth-shape1/proof.bin")).expect("proof");
    let root_hex = std::fs::read_to_string(format!("{SPEC}/MANIFEST.md")).expect("manifest");
    let r = root_hex
        .split("Periodic root: `")
        .nth(1)
        .and_then(|s| s.get(..64))
        .expect("root");
    let mut root = [0u8; 32];
    for i in 0..32 {
        root[i] = u8::from_str_radix(&r[2 * i..2 * i + 2], 16).expect("hex");
    }
    let (skel, streams) = deserialize_rounds_shared(&bytes, &params).expect("parses");
    let _ = stark_proofs::crypto::stark::transcript::kat::take();
    stark_verify_ext_rounds_shared_why(
        air,
        &skel,
        &streams,
        q,
        g,
        direct::EXTRA_BLOWUP_BITS,
        &root,
        &words,
    )
    .expect("verifies");
    let events = stark_proofs::crypto::stark::transcript::kat::take();
    let mut j = String::from("{\n  \"proof\": \"transfer-eth-shape1\",\n  \"note\": \"every Transcript operation of the Rust verifier replaying the proof bytes, in order: tag 0x00 new (data = label), 0x01 digest, 0x02 absorb (a vector is one event), 0x03/0x06/0x09 stream squeezes (accepted = lanes below p, in order), 0x04 query index squeeze, 0x05 nonce, 0x08 seed, 0x0A shape\",\n  \"events\": [\n");
    for (i, e) in events.iter().enumerate() {
        let lanes: Vec<String> = if matches!(e.tag, 0x03 | 0x06 | 0x09) {
            (0..4)
                .map(|k| u64::from_le_bytes(e.state[8 * k..8 * k + 8].try_into().unwrap()))
                .filter(|&w| w < P)
                .map(|w| w.to_string())
                .collect()
        } else {
            Vec::new()
        };
        let nonce = if e.tag == 0x05 && e.data.len() == 8 {
            format!(
                ", \"nonce\": {}",
                u64::from_le_bytes(e.data[..8].try_into().unwrap())
            )
        } else {
            String::new()
        };
        j.push_str(&format!(
            "    {{\"i\": {i}, \"tag\": \"0x{:02x}\", \"len\": {}, \"data\": \"{}\", \"state\": \"{}\", \"accepted\": [{}]{nonce}}}{}\n",
            e.tag,
            e.data.len(),
            if e.data.len() <= 64 { hex(&e.data) } else { format!("{}…", hex(&e.data[..32])) },
            hex(&e.state),
            lanes.join(", "),
            if i + 1 < events.len() { "," } else { "" }
        ));
    }
    j.push_str("  ]\n}\n");
    std::fs::write(format!("{out}/trace-transfer-eth-shape1.json"), j).expect("write");
    println!("{} transcript events", events.len());
}
