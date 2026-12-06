// NONOS Operating System (AGPL-3.0-or-later)
//! The attestation AIR's Poseidon constants as text, for a verifier written
//! from the specification (the Python reference reads it):
//!
//!     emit_poseidon8 > spec/attest8/poseidon.txt
//!
//! One `mds <row> <col> <value>` line per matrix entry, then one
//! `rc <round> <lane> <value>` line per round constant.

fn main() {
    print!("{}", air8::poseidon::Params::new().as_text());
}
