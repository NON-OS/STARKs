// NONOS Operating System (AGPL-3.0-or-later)
//! The prover as a wallet links it: typed errors, progress, cancellation,
//! and verification against the launch circuit's pinned periodic root.
//!
//! ```text
//! let cancel = AtomicBool::new(false);
//! let opts = Options { cache: Some(&bundled_cache), progress: Some(&|p, f| ui(p, f)), cancel: Some(&cancel) };
//! let (proof, publics) = prove_with(&request, &seed, &entropy, &opts)?;
//! verify(&proof.bytes, &publics, &bundled_cache)?;
//! ```
//!
//! Progress and cancellation act between the prover's phases. A phase runs
//! to its end once started; the longest, FRI with its grinds, is a few tens
//! of seconds on a phone.

use crate::{policy, Proof, Rank, PERIODIC_CUT};
use core::sync::atomic::{AtomicBool, Ordering};
use stark_proofs::crypto::stark::air::{
    domain_params_blown, share_paths, stark_verify_ext_rounds_positions,
    stark_verify_ext_rounds_shared_why, WiredMultiGen,
};
use stark_proofs::crypto::stark::air::{
    stark_prove_ext_rounds, stark_prove_ext_rounds_top_observed, stark_verify_ext_rounds_why,
};
use stark_proofs::crypto::stark::field::{Fp, P};
use stark_proofs::crypto::stark::fri::FRI_FOLD_LOG;
use stark_proofs::crypto::stark::merkle::{TreeTop, DIGEST_BYTES};
use stark_proofs::host::{build_parts_with, Entropy};
use stark_proofs::proof_wire::{
    deserialize_rounds, deserialize_rounds_shared, serialize_rounds, serialize_rounds_shared,
    ParamSet,
};
use stark_proofs::recursion_assembly::inner::{hasher, hide_at};
use stark_proofs::shield::batch::assemble;
use stark_proofs::shield::join::publics::WORDS;
use stark_proofs::shield::join::{join_split_shape, JoinSplit};
use stark_proofs::shield::member::TREE_DEPTH;
use stark_proofs::shield_params::direct;
use stark_proofs::zk_rank::check_fri_rank;

mod inner;
mod shared;
mod types;

pub(crate) use inner::prove_inner;
#[cfg(test)]
pub(crate) use shared::{share_under, verify_shared_under};
pub use shared::{to_shared, verify_shared};
pub use types::*;

/// A cache from bytes, refused unless every stored level hashes up to the
/// launch circuit's periodic root at the prover's cut. Any refusal is
/// `Error::Cache`, so a wallet rebuilds rather than failing every proof.
pub fn load_cache(bytes: &[u8]) -> Result<TreeTop, Error> {
    let top = TreeTop::from_bytes(bytes).ok_or_else(|| Error::Cache("malformed".into()))?;
    if top.chunk() != 1usize << PERIODIC_CUT {
        return Err(Error::Cache("its cut is not the prover's".into()));
    }
    if top.root()[..DIGEST_BYTES] != PERIODIC_ROOT {
        return Err(Error::Cache(
            "its root is not the launch circuit's periodic root".into(),
        ));
    }
    Ok(top)
}

/// Prove a spend, with progress and cancellation. Returns the proof and its
/// 36 public words. The proof is verified before it is returned.
pub fn prove_with(
    request: &str,
    seed: &str,
    entropy: &[u8],
    opts: &Options<'_>,
) -> Result<(Proof, [u64; WORDS]), Error> {
    let top = opts.cache.map(load_cache).transpose()?;
    let (proof, _) = prove_inner(request, seed, entropy, top.as_ref(), opts)?;
    let publics: [u64; WORDS] = proof
        .publics
        .clone()
        .try_into()
        .map_err(|_| Error::Circuit("the statement is not 36 words".into()))?;
    Ok((proof, publics))
}

/// Verify a proof against its 36 public words, with the periodic root taken
/// from the cache after it is checked against `PERIODIC_ROOT`.
pub fn verify(proof: &[u8], publics: &[u64], cache: &[u8]) -> Result<(), Error> {
    let top = load_cache(cache)?;
    let (q, grind) = point_of(proof, publics)?;
    let (words, air, params) = statement_at(publics, q, grind)?;
    let extra = direct::EXTRA_BLOWUP_BITS;
    let rounds = deserialize_rounds(proof, &params).ok_or_else(|| {
        Error::NotVerified("not a proof at the launch point for this circuit".into())
    })?;
    stark_verify_ext_rounds_why(air, &rounds, q, grind, extra, &top.root(), &words)
        .map_err(|why| Error::NotVerified(why.to_string()))
}

/// The statement 36 public words name: the words as field elements, the
/// launch circuit over them, and its parameter set. Refuses a count other
/// than 36 and a word at or above p.
fn statement(publics: &[u64]) -> Result<(Vec<Fp>, WiredMultiGen, ParamSet), Error> {
    statement_at(publics, direct::N_QUERIES, direct::GRIND_BITS)
}

/// The query point a proof's header names. On v1 there is one, the launch
/// point. On the format 7 transcript the header's parameter identity must be one of the accepted
/// shapes' identities over this statement's circuit; the shape's query count
/// and grind are then this verifier's own constants for that identity, never
/// numbers read from the proof.
fn point_of(proof: &[u8], publics: &[u64]) -> Result<(usize, u32), Error> {
    #[cfg(feature = "fri8")]
    {
        let (_, air, _) = statement(publics)?;
        let h = stark_proofs::proof_wire::read_header(proof)
            .ok_or_else(|| Error::NotVerified("no header".into()))?;
        for (_, q, g) in stark_proofs::crypto::stark::fri_ext::QUERY_SHAPES {
            if ParamSet::of(&air, q, g, direct::EXTRA_BLOWUP_BITS).id() == h.params {
                return Ok((q, g));
            }
        }
        Err(Error::NotVerified(
            "the header names no accepted shape".into(),
        ))
    }
    #[cfg(not(feature = "fri8"))]
    {
        let _ = (proof, publics);
        Ok((direct::N_QUERIES, direct::GRIND_BITS))
    }
}

fn statement_at(
    publics: &[u64],
    q: usize,
    grind: u32,
) -> Result<(Vec<Fp>, WiredMultiGen, ParamSet), Error> {
    if publics.len() != WORDS {
        return Err(Error::Request(format!(
            "{} public words, not {WORDS}",
            publics.len()
        )));
    }
    if publics.iter().any(|&v| v >= P) {
        return Err(Error::Request("a public word is not below p".into()));
    }
    let words: Vec<Fp> = publics.iter().map(|&v| Fp::from_u64(v)).collect();
    let air = join_split_shape(TREE_DEPTH, &words);
    let params = ParamSet::of(&air, q, grind, direct::EXTRA_BLOWUP_BITS);
    Ok((words, air, params))
}

/// Decide the zero-knowledge rank condition (R) for a proof before it is
/// sent (stark_proofs/docs/12-zero-knowledge.md Section 4.4): `Ok` when it holds, which makes
/// the proof exactly simulatable beyond FRI layer zero. A wallet runs this on
/// every proof until the condition is a theorem.
pub fn zk_fri_rank_check(proof: &[u8], publics: &[u64]) -> Result<(), Error> {
    let r = stark_proofs::zk_rank::check_fri_rank(proof, publics, 3).map_err(Error::NotVerified)?;
    if r.holds {
        Ok(())
    } else {
        Err(Error::NotVerified(format!(
            "the rank condition was not certified: {} of {} after {} subsets",
            r.mask_rank, r.bound, r.attempts
        )))
    }
}
