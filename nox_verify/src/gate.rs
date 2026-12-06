// NONOS Operating System (AGPL-3.0-or-later)
//! The attestation gate over both formats, with no downgrade.
//!
//! A gate states the format it requires; the proof's own header names the
//! format it was made in, and the two must agree before either verifier runs.
//! Format 8 binds its format into its transcript (the label `NONOS-STARK8` and
//! its parameter identity are the first things absorbed) and its wire opens
//! with `NOX8`; format 7's opens with `NOXP` and its format byte 7, which its
//! verifier checks. A gate that requires format 8 therefore refuses every
//! format 7 proof, valid or not, and the other way round; and each format's
//! acceptance is exactly its own verifier's, format 7's unchanged
//! (`crate::verify` with `statements::ATTEST`).
//!
//! ```ignore
//! nox_verify::gate::verify_attestation(Format::Eight, proof_bytes, &words)?;
//! ```

use crate::{format8, statements, Refusal as Seven};

/// The proof formats the gate knows.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Format {
    /// `nonos-stark`'s format 7.
    Seven,
    /// `stark8`'s format 8.
    Eight,
}

/// Why the gate refused a proof.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    /// The proof's header names another format than the gate requires, or
    /// none.
    Format,
    /// Format 7's verifier refused it.
    Seven(Seven),
    /// Format 8's verifier refused it.
    Eight(format8::Refusal),
}

/// The format a proof's header names, if any.
pub fn format_of(proof: &[u8]) -> Option<Format> {
    match proof.get(..5)? {
        [b'N', b'O', b'X', b'8', _] => Some(Format::Eight),
        [b'N', b'O', b'X', b'P', 7] => Some(Format::Seven),
        _ => None,
    }
}

/// Accept an attestation `proof` for its nine `words` in the format the gate
/// requires, or say why not.
pub fn verify_attestation(required: Format, proof: &[u8], words: &[u64]) -> Result<(), Refusal> {
    if format_of(proof) != Some(required) {
        return Err(Refusal::Format);
    }
    match required {
        Format::Seven => crate::verify(&statements::ATTEST, proof, words).map_err(Refusal::Seven),
        Format::Eight => format8::verify_attestation(proof, words).map_err(Refusal::Eight),
    }
}
