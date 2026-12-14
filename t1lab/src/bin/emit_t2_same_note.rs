// NONOS Operating System (AGPL-3.0-or-later)
//! A T2 proof of a statement every verifier must refuse: one ETH note of
//! 500 spent as both inputs, so its two nullifiers are equal and the outputs
//! carry 1,000. The constraints hold for it, so the proof is valid; only the
//! check of the public words refuses it. The native verifier, the reference
//! and the generated Yul and Vyper verifiers refuse it; the T2 verifier on
//! mainnet does not, and the pool refuses it (`transfer.vy`, "spent").
//! Built with the `forge` feature only, from fixed entropy.
//!
//!     cargo run --release -p t1lab --features forge --bin emit_t2_same_note <out-dir>
//!
//! Writes `proof.bin`, `words.json` and a manifest.

use air8::shield::fixture::{d, place};
use air8::shield::witness::{Input, Output, Witness};
use air8::shield::{air::TransferAir, layout::public, trace::trace};
use stark8::hash::Keccak35;
use stark8::keccak::keccak256;
use stark8::stark::{prove_with, verify_with, T2};
use stark8::wire::{decode_compact, encode_compact};
use stark8::Fp;

fn main() {
    let out = std::env::args().nth(1).unwrap_or_else(|| {
        eprintln!("usage: emit_t2_same_note <out-dir>");
        std::process::exit(2)
    });
    let o = |s: u64, v| Output {
        t: d([s, s + 1, s + 2, s + 3]),
        v,
    };
    let input = Input {
        dummy: false,
        v: 500,
        r: [5u64, 1, 2].map(Fp::new),
        pos: 5,
        siblings: Vec::new(),
        seed: d([0; 4]),
    };
    let mut w = Witness {
        sk: d([1, 2, 3, 4]),
        asset: [Fp::ZERO; 3],
        inputs: [input.clone(), input],
        outputs: [o(20, 400), o(40, 300), o(60, 285)],
        n: 2,
        insert_siblings: Vec::new(),
        queue: [
            d([101, 102, 103, 104]),
            d([201, 202, 203, 204]),
            d([0; 4]),
            d([0; 4]),
        ],
        bound: vec![(0, 11_155_111)],
        fee: 10,
        tip: 5,
        amount_in: 0,
        amount_out: 0,
    };
    let leaves = [(w.inputs[0].pos, w.cm_in(0))];
    place(&mut w, &leaves, &[]);
    let words = w.words();
    assert_eq!(
        words[public::NF[0]..public::NF[1]],
        words[public::NF[1]..public::CM[0]],
        "one nullifier twice"
    );
    assert!(
        TransferAir::new(&words).is_none(),
        "the native statement check refuses it"
    );
    let air = TransferAir::admitting_one_note_twice(&words).expect("words");
    let proof = prove_with::<Keccak35, _>(&air, &trace(&w), &T2, b"t2 same note").expect("proves");
    let bytes = encode_compact::<Keccak35, _>(&air, &T2, &proof).expect("binary trees");
    let back = decode_compact::<Keccak35, _>(&bytes, &air, &T2).expect("decodes");
    assert_eq!(
        verify_with::<Keccak35, _>(&air, &back, &T2),
        Ok(()),
        "valid without the word check"
    );
    let ws: Vec<String> = words.iter().map(u64::to_string).collect();
    let hex: String = keccak256(&bytes)
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect();
    let manifest = format!(
        "# One note spent twice, at the T2 set\n\nA statement every verifier must refuse: one ETH note of 500 spent as both inputs, so the two nullifiers are equal (words {} to {} and {} to {}), and three outputs of 400, 300 and 285 with a fee of 10 and a tip of 5. The constraints hold for it, so the proof is valid: `stark8` verifies it against the AIR built without the word check. `TransferAir::new`, `ref/transfer_air.py`, and the Yul and Vyper verifiers generated here refuse it by its words. The T2 verifier deployed on mainnet from `875988c` predates that check and accepts it; the pool refuses it (`contracts/src/transfer.vy`, \"spent\"). Written by `emit_t2_same_note` of `t1lab`, feature `forge`, from the entropy `t2 same note`.\n\n| bytes | keccak256 |\n|---|---|\n| {} | `{hex}` |\n",
        public::NF[0],
        public::NF[1] - 1,
        public::NF[1],
        public::CM[0] - 1,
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
    write("MANIFEST.md", manifest.as_bytes());
    println!("{} bytes", bytes.len());
}
