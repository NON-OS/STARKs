// NONOS Operating System (AGPL-3.0-or-later)

//! The format 6 shared-path encoding: a verified proof re-encoded with its
//! query streams shared, and verified in that form (stark_proofs/docs/14-shared-paths.md).

use super::*;

/// A launch proof re-encoded as format 6, its paths shared
/// (stark_proofs/docs/14-shared-paths.md). The proof is verified first, which is what
/// yields the positions the streams are ordered by; a proof that does not
/// verify is not re-encoded.
pub fn to_shared(proof: &[u8], publics: &[u64], cache: &[u8]) -> Result<Vec<u8>, Error> {
    share_under(proof, publics, &load_cache(cache)?.root())
}

/// Verify a format 6 proof against its 36 public words.
pub fn verify_shared(proof: &[u8], publics: &[u64], cache: &[u8]) -> Result<(), Error> {
    verify_shared_under(proof, publics, &load_cache(cache)?.root())
}

pub(crate) fn share_under(
    proof: &[u8],
    publics: &[u64],
    root: &[u8; 32],
) -> Result<Vec<u8>, Error> {
    let (q, grind) = point_of(proof, publics)?;
    let (words, air, params) = statement_at(publics, q, grind)?;
    let extra = direct::EXTRA_BLOWUP_BITS;
    let log_n = domain_params_blown(&air, extra).0;
    let rounds = deserialize_rounds(proof, &params).ok_or_else(|| {
        Error::NotVerified("not a proof at the launch point for this circuit".into())
    })?;
    let positions = stark_verify_ext_rounds_positions(air, &rounds, q, grind, extra, root, &words)
        .map_err(|why| Error::NotVerified(why.to_string()))?;
    let shared = share_paths(&rounds, &positions, log_n)
        .ok_or_else(|| Error::NotVerified("the proof's paths do not share".into()))?;
    Ok(serialize_rounds_shared(&rounds, &shared, &params))
}

pub(crate) fn verify_shared_under(
    proof: &[u8],
    publics: &[u64],
    root: &[u8; 32],
) -> Result<(), Error> {
    let (q, grind) = point_of(proof, publics)?;
    let (words, air, params) = statement_at(publics, q, grind)?;
    let extra = direct::EXTRA_BLOWUP_BITS;
    let (skeleton, shared) = deserialize_rounds_shared(proof, &params).ok_or_else(|| {
        Error::NotVerified("not a format 6 proof at the launch point for this circuit".into())
    })?;
    stark_verify_ext_rounds_shared_why(air, &skeleton, &shared, q, grind, extra, root, &words)
        .map_err(|why| Error::NotVerified(why.to_string()))
}
