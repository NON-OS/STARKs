// NONOS Operating System (AGPL-3.0-or-later)
//! The gate's format 8 check over a directory of cases, for differential
//! testing against the reference verifier (`ref/differential.py`):
//!
//!     verify8_cases <dir>
//!
//! Each case is `<name>.bin`, the proof, and `<name>.words`, its decimal
//! words on one line: nine for an attestation, sixty-six for a transfer.
//! Prints `<name> ok` or `<name> refused <reason>` per case, sorted by name.

use nox_verify::format8::{verify_attestation, verify_transfer};

fn main() {
    let dir = std::env::args().nth(1).unwrap_or_else(|| {
        eprintln!("usage: verify8_cases <dir>");
        std::process::exit(2)
    });
    let mut names: Vec<String> = std::fs::read_dir(&dir)
        .unwrap_or_else(|e| panic!("{dir}: {e}"))
        .filter_map(|e| e.ok()?.file_name().into_string().ok())
        .filter_map(|n| n.strip_suffix(".bin").map(str::to_owned))
        .collect();
    names.sort();
    for name in names {
        let proof = std::fs::read(format!("{dir}/{name}.bin")).unwrap_or_default();
        let text = std::fs::read_to_string(format!("{dir}/{name}.words")).unwrap_or_default();
        let words: Option<Vec<u64>> = text.split_whitespace().map(|w| w.parse().ok()).collect();
        // Nine words are an attestation, sixty-six a transfer.
        let check = |w: Vec<u64>| match w.len() {
            66 => verify_transfer(&proof, &w),
            _ => verify_attestation(&proof, &w),
        };
        match words.map(check) {
            Some(Ok(())) => println!("{name} ok"),
            Some(Err(r)) => println!("{name} refused {r:?}"),
            None => println!("{name} refused Words"),
        }
    }
}
