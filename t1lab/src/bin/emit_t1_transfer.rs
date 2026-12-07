// NONOS Operating System (AGPL-3.0-or-later)
//! A pinned transfer proof at the T1 set, for the on-chain verifier's tests
//! and gas: the example transfer (`air8::shield::fixture`) proved at rate
//! 2^-7, 23 queries, grinds 20/20/20, final degree 2^6, binary trees,
//! 25-byte Keccak digests, the compact wire, from fixed entropy.
//!
//!     emit_t1_transfer <out-dir>
//!
//! Writes `proof.bin`, `words.json`, `kat.txt` (every challenge drawn),
//! `shape.txt` (every count the encoding depends on) and a manifest.

use air8::shield::{air::TransferAir, fixture::example, layout::public, trace::trace};
use stark8::air::Air;
use stark8::hash::Keccak25;
use stark8::keccak::keccak256;
use stark8::stark::{prove_with, replay::checkpoints, verify_with, Params};
use stark8::wire::{decode_compact, encode_compact, Shape};

pub const T1: Params = Params {
    log_blowup: 7,
    queries: 23,
    query_grind: 20,
    commit_grind: 20,
    deep_grind: 20,
    final_log: 6,
    log_arity: 1,
};

fn main() {
    let out = std::env::args().nth(1).unwrap_or_else(|| {
        eprintln!("usage: emit_t1_transfer <out-dir>");
        std::process::exit(2)
    });
    let w = example();
    let words = w.words();
    let air = TransferAir::new(&words).expect("words");
    let proof = prove_with::<Keccak25, _>(&air, &trace(&w), &T1, b"t1 transfer").expect("proves");
    let bytes = encode_compact::<Keccak25, _>(&air, &T1, &proof).expect("binary trees");
    let back = decode_compact::<Keccak25, _>(&bytes, &air, &T1).expect("decodes");
    assert_eq!(verify_with::<Keccak25, _>(&air, &back, &T1), Ok(()));
    let s = Shape::of(&air, &T1).expect("a shape");
    // The counts the encoding depends on, then the rest of the set, so the
    // generators and the reference read the set from here alone.
    let shape = format!(
        "width {}\nchunks {}\nqueries {}\nlog_l {}\nfolds {}\nlast {}\nlog_arity {}\n\
         log_blowup {}\nquery_grind {}\ncommit_grind {}\ndeep_grind {}\nfinal_log {}\n\
         words {}\nsets {}\nrules {}\nfee_at {}\nasset_at {}\ndepth {}\n",
        s.width,
        s.chunks,
        s.queries,
        s.log_l,
        s.folds,
        s.last,
        s.log_arity,
        T1.log_blowup,
        T1.query_grind,
        T1.commit_grind,
        T1.deep_grind,
        T1.final_log,
        words.len(),
        air.row_sets().len(),
        air.row_constraints().len(),
        public::FEE,
        public::ASSET,
        air8::shield::layout::DEPTH
    );
    let ws: Vec<String> = words.iter().map(u64::to_string).collect();
    let kat = checkpoints::<Keccak25, _>(&air, &proof, &T1).expect("a shape");
    let hex: String = keccak256(&bytes)
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect();
    let manifest = format!(
        "# Transfer at the T1 set, pinned proof\n\nThe example transfer (`air8::shield::fixture`) proved at rate 2^-{}, {} queries, grinds {} (query), {} (commit) and {} (DEEP), final degree 2^{}, binary trees, from the entropy `t1 transfer`; 25-byte Keccak digests (`stark8::hash::Keccak25`), compact wire (version 2). `words.json` holds its {} public words, `kat.txt` every challenge its transcript draws, `shape.txt` the set and the counts its encoding depends on. Written by `emit_t1_transfer` of `t1lab`.\n\nSoundness: 100.24 summed bits (Johnson radius, BCIKS20), every grind one nonce and credited in full, proved in Lean with no axioms: `Shield.T1.t1_summed_bits` (`lean/Shield/T1.lean`), between 2^-100.3 and 2^-100.2.\n\n| bytes | keccak256 |\n|---|---|\n| {} | `{hex}` |\n",
        T1.log_blowup,
        T1.queries,
        T1.query_grind,
        T1.commit_grind,
        T1.deep_grind,
        T1.final_log,
        words.len(),
        bytes.len()
    );
    let write = |name: &str, data: &[u8]| {
        std::fs::write(format!("{out}/{name}"), data).unwrap_or_else(|e| panic!("{out}: {e}"))
    };
    std::fs::create_dir_all(&out).unwrap_or_else(|e| panic!("{out}: {e}"));
    write("proof.bin", &bytes);
    write(
        "words.json",
        format!("{{\"words\": [{}]}}\n", ws.join(", ")).as_bytes(),
    );
    write("kat.txt", kat.as_bytes());
    write("shape.txt", shape.as_bytes());
    write("MANIFEST.md", manifest.as_bytes());
    println!("{} bytes", bytes.len());
}
