// NONOS Operating System (AGPL-3.0-or-later)

//! Prints the transfer AIR as Lean data (`t1lab::lean_air`). With a path, the
//! file is written there; with none, it goes to stdout, which tools/check.sh
//! captures and diffs against lean/Shield/Air/Generated.lean.
//!
//!     emit_lean_air [out-file]

use std::io::Write;

fn main() {
    let text = t1lab::lean_air::generate();
    match std::env::args().nth(1) {
        Some(path) => std::fs::write(&path, text).expect("write the Lean file"),
        None => std::io::stdout()
            .write_all(text.as_bytes())
            .expect("stdout"),
    }
}
