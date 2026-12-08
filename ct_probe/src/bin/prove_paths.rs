// NONOS Operating System (AGPL-3.0-or-later)

//! The prover on secrets up to the transcript (`ct_probe::stages`): an NPW1
//! transfer that passes the checks (written by `ops_paths gen`, secrets
//! from a seed), its trace, entropy from a digest of its bytes, then
//! `trace_stage` and `comp_stage`, which `ci/ct_trace.py` collects in.
//!
//!     prove_paths <file>

fn main() {
    let file = std::env::args().nth(1).expect("usage: prove_paths <file>");
    let npw = std::fs::read(file).expect("an NPW1 file");
    let root = ct_probe::stages::run(&ct_probe::stages::prepare(&npw));
    println!("composition root {:02x}{:02x}..", root[0], root[1]);
}
