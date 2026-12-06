// NONOS Operating System (AGPL-3.0-or-later)

//! The prover proper behind `prove_with`: the join-split proved and checked
//! phase by phase, with progress and cancellation between phases.

use super::*;

pub(crate) fn prove_inner(
    request: &str,
    seed: &str,
    entropy: &[u8],
    top: Option<&TreeTop>,
    opts: &Options<'_>,
) -> Result<(Proof, Vec<u8>), Error> {
    let weakened = policy::check(request, &policy::own_keys(seed)).map_err(Error::Policy)?;
    let (q, grind, extra) = (
        direct::N_QUERIES,
        direct::GRIND_BITS,
        direct::EXTRA_BLOWUP_BITS,
    );
    // Every random value below is drawn from the hedged stream, never from the
    // caller's bytes alone: reused bytes under another spend stay safe.
    let stream = crate::hedge::hedge(entropy, seed, request).map_err(Error::Entropy)?;
    let mut e = Entropy::new(&stream);
    let (parts, created) = {
        let mut words = |n: usize| e.words(n);
        build_parts_with(request, seed, &mut words).map_err(Error::Request)?
    };
    let mut b = assemble(vec![parts.parts]);
    let intent = b
        .intents
        .pop()
        .ok_or_else(|| Error::Circuit("the spend assembled no statement".into()))?;
    let mut js = JoinSplit {
        wired: b.wired,
        witness: b.witness,
        intent,
    };
    opts.report(Phase::Request, 0.03);
    if opts.cancelled() {
        return Err(Error::Cancelled);
    }

    let h = hasher();
    let w = e.words(4).map_err(Error::Entropy)?;
    let s: [Fp; 4] = [w[0], w[1], w[2], w[3]];
    let blind = hide_at(&h, &mut js, &s, q, 1usize << FRI_FOLD_LOG);
    let params = ParamSet::of(&js.wired, q, grind, extra);
    let publics = js.intent.clone();
    let mut witness = js.witness;
    opts.report(Phase::Blinding, 0.05);

    let observe = |name: &'static str| -> bool {
        if let Some((p, f)) = Phase::of(name) {
            opts.report(p, f);
        }
        !opts.cancelled()
    };
    let (rounds, air, root, cache) = match top {
        Some(top) => {
            let proved = stark_prove_ext_rounds_top_observed(
                js.wired,
                &mut witness,
                q,
                grind,
                extra,
                &publics,
                top,
                &blind,
                &observe,
            );
            let Some((rounds, air)) = proved else {
                return Err(if opts.cancelled() {
                    Error::Cancelled
                } else {
                    Error::Cache("the periodic cache is not this circuit's".into())
                });
            };
            (rounds, air, top.root(), Vec::new())
        }
        None => {
            let (rounds, tree, air) = stark_prove_ext_rounds(
                js.wired,
                &mut witness,
                q,
                grind,
                extra,
                &publics,
                None,
                &blind,
            )
            .ok_or_else(|| {
                Error::Circuit(
                    "the circuit carries no permutation columns above its regions".into(),
                )
            })?;
            let cache = TreeTop::of(&tree, PERIODIC_CUT)
                .map(|t| t.to_bytes())
                .unwrap_or_default();
            (rounds, air, tree.root(), cache)
        }
    };
    drop(witness);
    stark_verify_ext_rounds_why(air, &rounds, q, grind, extra, &root, &publics).map_err(|why| {
        Error::NotVerified(format!(
            "the proof does not verify, nothing returned: {why}"
        ))
    })?;
    opts.report(Phase::Verified, 1.0);
    let fri = &rounds.pre.proof.fri;
    let grind_hashes = fri
        .pow_chain
        .iter()
        .chain(&fri.fold_nonces)
        .fold(fri.pow_nonce, |a, n| a.saturating_add(*n));
    let bytes = serialize_rounds(&rounds, &params);
    let words: Vec<u64> = publics.iter().map(|v| v.to_u64()).collect();
    /*
     * The rank condition on the bytes that leave, before they leave. A proof
     * is returned only with a certificate beside it; a shortfall returns
     * nothing and the caller proves again with fresh entropy.
     */
    let r = check_fri_rank(&bytes, &words, 3).map_err(Error::NotVerified)?;
    if !r.holds {
        return Err(Error::Rank(format!(
            "{} of {} certified after {} subsets; prove again with fresh entropy",
            r.mask_rank, r.bound, r.attempts
        )));
    }
    let proof = Proof {
        weakened,
        grind_hashes,
        rank: Rank {
            bound: r.bound,
            certified: r.mask_rank,
            subsets: r.attempts,
        },
        bytes,
        publics: words,
        created,
    };
    Ok((proof, cache))
}
