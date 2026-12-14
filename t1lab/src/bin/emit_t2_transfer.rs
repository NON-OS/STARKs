// NONOS Operating System (AGPL-3.0-or-later)
//! A pinned transfer proof at the T2 set, for the tests of the on-chain verifier
//! and gas: the example transfer (`air8::shield::fixture`) proved at rate
//! 2^-9, 27 queries, grinds 24/24/24, final degree 2^8, binary trees,
//! 35-byte Keccak35 digests and transcript, the compact wire, from fixed
//! entropy.
//!
//!     emit_t2_transfer <out-dir>
//!
//! Writes `proof.bin`, `words.json`, `kat.txt` (every challenge drawn),
//! `shape.txt` (every count the encoding depends on) and a manifest.

use air8::shield::{air::TransferAir, fixture::example, layout::public, trace::trace};
use stark8::air::Air;
use stark8::hash::Keccak35;
use stark8::keccak::keccak256;
use stark8::stark::{prove_with, replay::checkpoints, verify_with, T2};
use stark8::wire::{decode_compact, encode_compact, Shape};

fn main() {
    let out = std::env::args().nth(1).unwrap_or_else(|| {
        eprintln!("usage: emit_t2_transfer <out-dir>");
        std::process::exit(2)
    });
    let w = example();
    let words = w.words();
    let air = TransferAir::new(&words).expect("words");
    let proof = prove_with::<Keccak35, _>(&air, &trace(&w), &T2, b"t2 transfer").expect("proves");
    let bytes = encode_compact::<Keccak35, _>(&air, &T2, &proof).expect("binary trees");
    let back = decode_compact::<Keccak35, _>(&bytes, &air, &T2).expect("decodes");
    assert_eq!(verify_with::<Keccak35, _>(&air, &back, &T2), Ok(()));
    let s = Shape::of(&air, &T2).expect("a shape");
    // The counts the encoding depends on, then the rest of the set, so the
    // generators and the reference read the set from here alone.
    let shape = format!(
        "width {}\nchunks {}\nqueries {}\nlog_l {}\nfolds {}\nlast {}\nlog_arity {}\n\
         log_blowup {}\nzk_margin {}\nquery_grind {}\ncommit_grind {}\ndeep_grind {}\nfinal_log {}\n\
         words {}\nsets {}\nrules {}\nfee_at {}\nasset_at {}\ndepth {}\npair_gammas {}\n",
        s.width,
        s.chunks,
        s.queries,
        s.log_l,
        s.folds,
        s.last,
        s.log_arity,
        T2.log_blowup,
        T2.zk_margin,
        T2.query_grind,
        T2.commit_grind,
        T2.deep_grind,
        T2.final_log,
        words.len(),
        air.row_sets().len(),
        air.row_constraints().len(),
        public::FEE,
        public::ASSET,
        air8::shield::layout::DEPTH,
        u8::from(T2.pair_gammas)
    );
    let ws: Vec<String> = words.iter().map(u64::to_string).collect();
    let kat = checkpoints::<Keccak35, _>(&air, &proof, &T2).expect("a shape");
    let hex: String = keccak256(&bytes)
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect();
    let manifest = format!(
        "# Transfer at the T2 set, pinned proof\n\nThe example transfer (`air8::shield::fixture`) proved at rate 2^-{}, {} queries, grinds {} (query), {} (commit) and {} (DEEP), final degree 2^{}, binary trees, from the entropy `t2 transfer`; 35-byte digests and transcript of two Keccak-256 calls each (`stark8::hash::Keccak35`), compact wire (version 2); DEEP draws a coefficient for every column at z and another at gz. `words.json` holds its {} public words, `kat.txt` every challenge its transcript draws, `shape.txt` the set and the counts its encoding depends on. Written by `emit_t2_transfer` of `t1lab`.\n\nSoundness: 141.4 summed bits (Johnson radius, BCIKS20, proximity m = 5), every grind one nonce and credited in full, and 280-bit digests and transcript state, so a collision costs about 2^140 Keccak calls; the sum is proved in Lean with no axioms (`lean/Shield/T2.lean`).\n\n| bytes | keccak256 |\n|---|---|\n| {} | `{hex}` |\n",
        T2.log_blowup,
        T2.queries,
        T2.query_grind,
        T2.commit_grind,
        T2.deep_grind,
        T2.final_log,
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
