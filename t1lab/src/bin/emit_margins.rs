// NONOS Operating System (AGPL-3.0-or-later)

//! Replays at another margin, for the verifier fuzz (ci/verifier_fuzz.py):
//! the example transfer of spec/t1 and the user transfer of spec/t1-user,
//! each proved with every parameter of the T1 set but the random-row margin,
//! at margins 2 to 6, 8 and 9. Every one is a valid proof of its statement
//! at its own margin, and the T1 verifiers, which name margin 7 in the set
//! identity, must refuse each.
//!
//!     emit_margins <out-dir>
//!
//! Writes `<out-dir>/<t1|user>_m<margin>/proof.bin` and `words.json`.

use air8::shield::{air::TransferAir, fixture::example, input::parse, trace::trace, witness::Witness};
use stark8::hash::Keccak25;
use stark8::stark::{prove_with, verify_with, Params, T1};
use stark8::wire::{decode_compact, encode_compact};

const SPEC: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../spec/t1-user/witness.npw");

fn emit(out: &str, name: &str, w: &Witness) {
    let words = w.words();
    let air = TransferAir::new(&words).expect("words");
    for m in [2, 3, 4, 5, 6, 8, 9] {
        let p = Params { zk_margin: m, ..T1 };
        let proof = prove_with::<Keccak25, _>(&air, &trace(w), &p, b"margin replay").expect("proves");
        let bytes = encode_compact::<Keccak25, _>(&air, &p, &proof).expect("binary trees");
        let back = decode_compact::<Keccak25, _>(&bytes, &air, &p).expect("decodes");
        assert_eq!(verify_with::<Keccak25, _>(&air, &back, &p), Ok(()), "valid at margin {m}");
        let dir = format!("{out}/{name}_m{m}");
        std::fs::create_dir_all(&dir).expect("a directory");
        std::fs::write(format!("{dir}/proof.bin"), &bytes).expect("proof.bin");
        let list: Vec<String> = words.iter().map(u64::to_string).collect();
        std::fs::write(format!("{dir}/words.json"), format!("{{\"words\": [{}]}}\n", list.join(", "))).expect("words.json");
    }
}

fn main() {
    let out = std::env::args().nth(1).unwrap_or_else(|| {
        eprintln!("usage: emit_margins <out-dir>");
        std::process::exit(2)
    });
    emit(&out, "t1", &example());
    let npw = std::fs::read(SPEC).expect("spec/t1-user/witness.npw");
    emit(&out, "user", &parse(&npw).expect("NPW1").w);
}
