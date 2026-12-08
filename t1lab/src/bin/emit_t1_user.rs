// NONOS Operating System (AGPL-3.0-or-later)

//! The NPW1 golden vectors of `spec/t1-user`: the user transfer of
//! `air8::shield::user` as NPW1 bytes, its proof at the T1 set from the
//! entropy `t1 user golden vector` and its 80 public words; and under `invalid/` one
//! witness for each refusal, named with the code the check gives it.
//!
//!     emit_t1_user <out-dir>

use air8::shield::air::TransferAir;
use air8::shield::check::check;
use air8::shield::encode::encode;
use air8::shield::input::Transfer;
use air8::shield::trace::trace;
use air8::shield::user::transfer;
use stark8::hash::Keccak25;
use stark8::keccak::keccak256;
use stark8::stark::{prove_with, verify_with, T1};
use stark8::wire::{decode_compact, encode_compact};
use stark8::Fp;

fn hex(b: &[u8]) -> String {
    keccak256(b).iter().map(|x| format!("{x:02x}")).collect()
}

/// Each refusal: its file name and the edit that causes it.
fn invalid() -> Vec<(&'static str, Box<dyn Fn(&mut Transfer)>)> {
    vec![
        (
            "2-wrong-path.npw",
            Box::new(|t: &mut Transfer| {
                t.w.inputs[0].siblings[4][0] = t.w.inputs[0].siblings[4][0] + Fp::ONE
            }),
        ),
        (
            "2-wrong-key.npw",
            Box::new(|t: &mut Transfer| t.w.sk[0] = t.w.sk[0] + Fp::ONE),
        ),
        (
            "4-wrong-insert-root.npw",
            Box::new(|t: &mut Transfer| t.root_old[0] = t.root_old[0] + Fp::ONE),
        ),
        (
            "6-spent-note.npw",
            Box::new(|t: &mut Transfer| t.spent.push(t.w.nf(1))),
        ),
        (
            "7-position-past-bound.npw",
            Box::new(|t: &mut Transfer| t.w.n = 4),
        ),
        (
            "9-unbalanced.npw",
            Box::new(|t: &mut Transfer| t.w.outputs[0].v += 1),
        ),
        (
            "11-amount-past-limit.npw",
            Box::new(|t: &mut Transfer| {
                let past = air8::shield::layout::VALUE_LIMIT;
                (t.w.amount_in, t.w.amount_out) = (past, past)
            }),
        ),
    ]
}

fn main() {
    let out = std::env::args().nth(1).unwrap_or_else(|| {
        eprintln!("usage: emit_t1_user <out-dir>");
        std::process::exit(2)
    });
    let write = |name: &str, data: &[u8]| {
        let path = format!("{out}/{name}");
        std::fs::write(&path, data).unwrap_or_else(|e| panic!("{path}: {e}"))
    };
    std::fs::create_dir_all(format!("{out}/invalid")).unwrap_or_else(|e| panic!("{out}: {e}"));
    let t = transfer();
    assert_eq!(check(&t), Ok(()));
    let npw = encode(&t);
    let words = t.w.words();
    let air = TransferAir::new(&words).expect("words");
    let proof = prove_with::<Keccak25, _>(&air, &trace(&t.w), &T1, b"t1 user golden vector")
        .expect("proves");
    let bytes = encode_compact::<Keccak25, _>(&air, &T1, &proof).expect("binary trees");
    let back = decode_compact::<Keccak25, _>(&bytes, &air, &T1).expect("decodes");
    assert_eq!(verify_with::<Keccak25, _>(&air, &back, &T1), Ok(()));
    let ws: Vec<String> = words.iter().map(u64::to_string).collect();
    write("witness.npw", &npw);
    write("proof.bin", &bytes);
    write(
        "words.json",
        format!("{{\"words\": [{}]}}\n", ws.join(", ")).as_bytes(),
    );
    let mut rows = vec![
        format!("| witness.npw | {} | `{}` |", npw.len(), hex(&npw)),
        format!("| proof.bin | {} | `{}` |", bytes.len(), hex(&bytes)),
    ];
    for (name, edit) in invalid() {
        let mut bad = transfer();
        edit(&mut bad);
        let code = check(&bad).expect_err("refused").code();
        assert!(name.starts_with(&format!("{code}-")), "{name}: code {code}");
        let b = encode(&bad);
        write(&format!("invalid/{name}"), &b);
        rows.push(format!("| invalid/{name} | {} | `{}` |", b.len(), hex(&b)));
    }
    let manifest = format!(
        "# A user transfer at the T1 set, NPW1 golden vectors\n\nThe user transfer of `air8::shield::user` (its own key, notes, tree and insert; tree depth 26) as NPW1 bytes (`witness.npw`, layout in `air8/src/shield/input.rs`), its proof at the T1 set from the entropy `t1 user golden vector` (`proof.bin`, compact wire, 25-byte Keccak digests) and its 80 public words (`words.json`). A page proves with entropy of its own; this one is fixed so the bytes reproduce. Under `invalid/`, one witness per refusal of `air8::shield::check`, its file named with the refusal code: 2 a path or key that does not rebuild the note root, 4 the insert root, 6 a nullifier named spent, 7 a position past 8n + 3, 9 unbalanced values, 11 a public amount at 2^61. Written by `emit_t1_user` of `t1lab`.\n\n| file | bytes | keccak256 |\n|---|---|---|\n{}\n",
        rows.join("\n")
    );
    write("MANIFEST.md", manifest.as_bytes());
    println!(
        "{} bytes of witness, {} bytes of proof",
        npw.len(),
        bytes.len()
    );
}
