# 26. Rejected: wrapping

Status: rejected. NØNOS proofs stay transparent STARKs end to end: no wrap into a succinct
proof, no trusted setup, no pairing curve, no BN254. The verifier on chain is the STARK verifier
of [docs/25](25-t1-verifier.md), and all optimisation effort goes there.

## What was considered

A succinct-wrap path: the transfer STARK verified by a recursive STARK, and that verified by a
PLONK circuit with KZG commitments on BLS12-381, checked on chain with the EIP-2537 precompiles.
It needed a powers-of-tau SRS (Filecoin's phase 1, truncated to 2^22 G1 powers) and the
verification key derived from it, pinned in the verifier.

## Why it was rejected

- **Trust.** KZG needs a structured reference string. Its soundness rests on at least one honest
  ceremony contributor, a trust assumption a transparent STARK does not have.
- **Assumptions.** Its soundness is conjectured, under the algebraic group model, the random
  oracle and q-DLOG on BLS12-381 (about 99 bits by estimate), where the STARK's is proven
  (about 100 summed bits, Johnson radius, BCIKS20) from hash assumptions alone.
- **Post-quantum.** Pairings fall to a quantum adversary (THREAT.md, adversary F); hashes keep
  their margin.
- **Surface.** A second proof system, a second field and a ceremony artefact would each be audited
  and maintained beside the STARK.

## The record: gas the wrap would have cost

Estimated at EIP-2537's Final prices, not measured; kept as the record of what was given up.

| item | cost |
|---|---:|
| pairing check, 2 pairs (32,600 a pair + 37,700) | 102,900 |
| G1 MSM, about 18 points (12,000 each, discount 0.677 at 16) | about 150,000 |
| Fr arithmetic, transcript, vanishing polynomial, one inversion | about 30,000 |
| calldata: about 9 G1 points, about 7 Fr scalars, the 66 words | about 40,000 |
| transaction base | 21,000 |
| **total (estimate)** | **about 350,000** |

The transparent verifier costs several times that (docs/25 gives the measured figures). That
difference is the price of no setup, no pairing curve and a proven bound, and it is paid on
purpose; the gas is reduced inside the STARK (FRI shape, multiproofs, calldata), not by wrapping it.

## The recursion layer in lean/Shield

`lean/Shield/RecursionLayer.lean`, `Params.recursion` and `Stack.layers` model a STARK verifying a
STARK, a transparent recursion layer hashed with Poseidon; they involve no SNARK, curve or setup.
They were named "wrap" until this record; the rename changed no statement.
