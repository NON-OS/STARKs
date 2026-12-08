// NONOS Operating System (AGPL-3.0-or-later)
//! Verify a format 8 attestation proof, what a boot or spawn gate calls, or a
//! format 8 transfer proof.
//!
//! The gate computes the nine words itself (`attest`), from the bytes it is
//! about to run, and passes them with the proof. The circuit is built from the
//! words; nothing in the proof names them. The parameter set is format 8's one
//! set, `spec/format8/params.txt`, compiled in.
//!
//! ```ignore
//! nox_verify::format8::verify_attestation(proof_bytes, &words)?;
//! ```

use air8::attest::{AttestAir, Statement};
use stark8::stark::{verify, Refusal as Engine, FORMAT8};
use stark8::wire::{decode, Shape};

/// Why a format 8 attestation proof was refused.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    /// The words are not a statement: a count other than nine, a word at or
    /// above p, or a kind that is never proven.
    Words,
    /// The bytes are not exactly one encoding of a proof of this shape.
    Encoding,
    /// The engine refused the proof.
    Proof(Engine),
}

/// The encoded length of every format 8 attestation proof.
pub fn proof_bytes() -> usize {
    let st = Statement::from_words(&[0; 9]).map(AttestAir::new);
    st.and_then(|a| Shape::of(&a, &FORMAT8))
        .map_or(0, |s| s.bytes())
}

/// Accept `proof` for the statement `words`, or say why not.
pub fn verify_attestation(proof: &[u8], words: &[u64]) -> Result<(), Refusal> {
    let st = Statement::from_words(words).ok_or(Refusal::Words)?;
    let air = AttestAir::new(st);
    let shape = Shape::of(&air, &FORMAT8).ok_or(Refusal::Encoding)?;
    if proof.len() != shape.bytes() {
        return Err(Refusal::Encoding);
    }
    let p = decode(proof, &shape).ok_or(Refusal::Encoding)?;
    verify(&air, &p, &FORMAT8).map_err(Refusal::Proof)
}

/// Accept a transfer `proof` for its 80 public words, or say why not.
pub fn verify_transfer(proof: &[u8], words: &[u64]) -> Result<(), Refusal> {
    let rows = air8::shield::layout::log_rows_for(FORMAT8.queries, FORMAT8.zk_margin);
    let air = air8::shield::air::TransferAir::with_log_rows(words, rows).ok_or(Refusal::Words)?;
    let shape = Shape::of(&air, &FORMAT8).ok_or(Refusal::Encoding)?;
    if proof.len() != shape.bytes() {
        return Err(Refusal::Encoding);
    }
    let p = decode(proof, &shape).ok_or(Refusal::Encoding)?;
    verify(&air, &p, &FORMAT8).map_err(Refusal::Proof)
}
