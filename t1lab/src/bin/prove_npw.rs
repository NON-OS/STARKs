// NONOS Operating System (AGPL-3.0-or-later)

//! Proves every NPW1 transfer under a directory, for the differential run
//! (`ci/diff_fuzz.py --npw`): each `<dir>/<name>/witness.npw` (as the pool
//! wallet core writes it with `Built::npw`) is parsed, checked, its words
//! compared with the `words.json` beside it, proved at the T1 set and
//! verified, and the proof written as `proof.bin` there.
//!
//!     prove_npw <dir>

use air8::shield::air::TransferAir;
use air8::shield::check::{check, wipe};
use air8::shield::input::parse;
use air8::shield::trace::trace;
use stark8::hash::Keccak25;
use stark8::keccak::keccak256;
use stark8::stark::{prove_with, verify_with, T1};
use stark8::wire::{decode_compact, encode_compact};

fn words(path: &str) -> Vec<u64> {
    let text = std::fs::read_to_string(path).unwrap_or_else(|e| panic!("{path}: {e}"));
    let inner = text
        .split('[')
        .nth(1)
        .and_then(|s| s.split(']').next())
        .expect("a list");
    inner
        .split(',')
        .map(|w| w.trim().parse().expect("a word"))
        .collect()
}

fn main() {
    let dir = std::env::args().nth(1).unwrap_or_else(|| {
        eprintln!("usage: prove_npw <dir>");
        std::process::exit(2)
    });
    let mut names: Vec<String> = std::fs::read_dir(&dir)
        .unwrap_or_else(|e| panic!("{dir}: {e}"))
        .map(|e| {
            e.expect("an entry")
                .file_name()
                .into_string()
                .expect("a name")
        })
        .collect();
    names.sort();
    for name in names {
        let at = format!("{dir}/{name}");
        let mut npw = std::fs::read(format!("{at}/witness.npw")).expect("witness.npw");
        let mut t = parse(&npw).unwrap_or_else(|| panic!("{name}: not NPW1"));
        assert_eq!(check(&t), Ok(()), "{name}: refused");
        let w = t.w.words();
        assert_eq!(w, words(&format!("{at}/words.json")), "{name}: the words");
        let air = TransferAir::new(&w).expect("the public words");
        let entropy = keccak256(&npw);
        let proof = prove_with::<Keccak25, _>(&air, &trace(&t.w), &T1, &entropy).expect("proves");
        let bytes = encode_compact::<Keccak25, _>(&air, &T1, &proof).expect("binary trees");
        let back = decode_compact::<Keccak25, _>(&bytes, &air, &T1).expect("decodes");
        assert_eq!(
            verify_with::<Keccak25, _>(&air, &back, &T1),
            Ok(()),
            "{name}"
        );
        std::fs::write(format!("{at}/proof.bin"), &bytes).expect("proof.bin");
        wipe(&mut t.w);
        npw.iter_mut().for_each(|b| *b = 0);
        println!("{name}: {} bytes of proof", bytes.len());
    }
}
