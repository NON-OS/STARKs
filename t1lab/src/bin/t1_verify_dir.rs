// NONOS Operating System (AGPL-3.0-or-later)
//! Every case of a directory through the T1 verifier, for the cross-test of
//! the verifiers (ci/cross_verify.py):
//!
//!     t1_verify_dir DIR
//!
//! For each NAME.bin with NAME.words beside it (one public word a line), in
//! name order, one line: NAME accept, or NAME refuse.

use air8::shield::air::TransferAir;
use stark8::hash::Keccak25;
use stark8::stark::{verify_with, T1};
use stark8::wire::decode_compact;

fn accepts(proof: &[u8], words: &[u64]) -> bool {
    let Some(air) = TransferAir::new(words) else {
        return false;
    };
    let Some(p) = decode_compact::<Keccak25, _>(proof, &air, &T1) else {
        return false;
    };
    verify_with::<Keccak25, _>(&air, &p, &T1).is_ok()
}

fn main() {
    let dir = std::env::args().nth(1).unwrap_or_else(|| {
        eprintln!("usage: t1_verify_dir DIR");
        std::process::exit(2)
    });
    let mut names: Vec<String> = std::fs::read_dir(&dir)
        .unwrap_or_else(|e| panic!("{dir}: {e}"))
        .filter_map(|e| e.ok()?.file_name().into_string().ok())
        .filter_map(|n| n.strip_suffix(".bin").map(str::to_string))
        .collect();
    names.sort();
    for n in names {
        let proof = std::fs::read(format!("{dir}/{n}.bin")).expect("the proof");
        let text = std::fs::read_to_string(format!("{dir}/{n}.words")).expect("the words");
        let words: Option<Vec<u64>> = text.lines().map(|l| l.trim().parse().ok()).collect();
        let ok = words.is_some_and(|w| accepts(&proof, &w));
        println!("{n} {}", if ok { "accept" } else { "refuse" });
    }
}
