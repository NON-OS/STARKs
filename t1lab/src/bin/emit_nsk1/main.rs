// NONOS Operating System (AGPL-3.0-or-later)

//! The NSK1 golden vectors of `spec/nsk1`: for each op of the shield device
//! API (`shield_kit`) and each status it gives, one request and the
//! response `handle` makes to it, over the user transfer of
//! `air8::shield::user`. Each file is named `op<op>-s<status>-<what>`.
//!
//!     emit_nsk1 <out-dir>

mod cases;

use shield_kit::{handle, read_response};
use stark8::keccak::keccak256;

fn main() {
    let out = std::env::args().nth(1).unwrap_or_else(|| {
        eprintln!("usage: emit_nsk1 <out-dir>");
        std::process::exit(2)
    });
    std::fs::create_dir_all(&out).unwrap_or_else(|e| panic!("{out}: {e}"));
    let mut rows = Vec::new();
    let mut write = |what: &str, req: Vec<u8>| -> Vec<u8> {
        let resp = handle(&mut req.clone());
        let (status, body) = read_response(&resp).expect("NSK1");
        let op = u16::from_le_bytes([req[4], req[5]]);
        let file = format!("op{op}-s{status}-{what}");
        for (ext, b) in [("req", &req), ("resp", &resp)] {
            let path = format!("{out}/{file}.{ext}");
            assert!(
                !std::path::Path::new(&path).exists(),
                "{file}: one case per name"
            );
            std::fs::write(&path, b).unwrap_or_else(|e| panic!("{path}: {e}"));
        }
        let hex: String = keccak256(&resp)
            .iter()
            .map(|x| format!("{x:02x}"))
            .collect();
        rows.push(format!(
            "| {file} | {} | {} | `{hex}` |",
            req.len(),
            resp.len()
        ));
        body.to_vec()
    };
    let proof = write("prove", cases::prove());
    for (what, req) in cases::requests(&proof) {
        write(what, req);
    }
    rows.sort();
    let text = format!(
        "# The shield device API, NSK1 golden vectors\n\nFor each op of `shield_kit` and each status it gives, one request (`.req`) and the response `handle` makes to it (`.resp`), byte for byte; the file name is `op<op>-s<status>-<what>`. The transfer is the user transfer of `air8::shield::user` (as `spec/t1-user/witness.npw`); each refusal edits it once. Status 11 is a public word past the range a proof carries (an amount at or past 2^61, an asset limb past its bits), refused by the checks before any proving. Status 10 (the prover refused a transfer that passed the checks) has no vector: no such transfer is known. Op 4 proves from the fixed entropy `{}`, so its proof reproduces; op 5 verifies that proof, and refuses it with one bit flipped. Written by `emit_nsk1` of `t1lab`; the shield_kit tests replay each request.\n\n| case | request bytes | response bytes | keccak256 of the response |\n|---|---|---|---|\n{}\n",
        String::from_utf8_lossy(cases::ENTROPY),
        rows.join("\n")
    );
    std::fs::write(format!("{out}/MANIFEST.md"), text).unwrap_or_else(|e| panic!("{out}: {e}"));
}
