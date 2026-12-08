// NONOS Operating System (AGPL-3.0-or-later)
//! Whether the native NPW1 parser (`air8::shield::input::parse`) takes a file:
//! prints `parsed` or `refused`, for `ci/npw_redteam.py` to hold the wasm
//! build to the same answer.
//!
//!     npw_parse <file.npw>

fn main() {
    let path = std::env::args().nth(1).expect("usage: npw_parse <file.npw>");
    let bytes = std::fs::read(&path).expect("a readable file");
    let parsed = air8::shield::input::parse(&bytes).is_some();
    println!("{}", if parsed { "parsed" } else { "refused" });
}
