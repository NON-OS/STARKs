# 5. The verifiers

Every verifier takes the statement's words from its caller, builds the AIR from them and refuses
anything outside one encoding. None takes a circuit, a key or a setup from the prover: the
proofs are transparent STARKs end to end, with no wrap into a succinct proof, no trusted setup and
no pairing curve.

| verifier | language | checks | where |
|---|---|---|---|
| the gate | Rust, `no_std` | the attestation and the transfer at the format 8 set, version 1 wire | `nox_verify::format8` |
| the engine | Rust | any AIR at any admitted set, either wire | `stark8::stark::verify_with`, `stark8::wire` |
| the reference | Python, standard library | the format 8 set and the T1 set, written from the protocol rather than ported | `ref/` |
| on chain | Vyper 0.4.3 | the transfer at the T1 set, compact wire | `evm/vyper/t1_verifier.vy` |
| on chain | Yul in Solidity 0.8.28 | the same | `evm/src/T1VerifierYul.sol`, behind `evm/vyper/t1_entry.vy` |
| on chain, a measurement | Solidity with Yul | the attestation at rate 2^-12, 13 queries after a 28-bit grind, four-ary trees, 105.5 summed bits (`stark_params::points::EVM8_ATTEST`, `spec/evm8/attest`): 866,019 execution gas (`evm/tests/test_attest8.py`) | `evm/src/Attest8Verifier.sol` |

## 5.1 The reference

`ref/` verifies every pinned proof and reproduces every challenge its `kat.txt` lists:
`python3 ref/t1.py` (the T1 transfer, 87 draws, and a flipped byte in each part refused),
`python3 ref/transfer8.py` (119 draws), `python3 ref/verify8.py` (the attestations).
`python3 ref/differential.py target/release/verify8_cases` runs the gate and the reference on
the pinned proofs and their mutants (flipped bytes, cut proofs, moved words, a fee at 2^61, an
asset limb past its width): 86 cases by default, 158 as CI runs it, and any difference in
acceptance or refusal class fails CI.

## 5.2 On chain

The T1 verifier checks, in order:

1. **The transcript** (`t1_replay.vy`, `T1Replay`): every word below p, the four amounts below
   2^61, the asset's limbs below 2^56, 2^56 and 2^48, as `TransferAir::new` does; the statement,
   every root, claim and nonce absorbed as its wire bytes; the three grinds; α, z, the 60 DEEP
   coefficients, the two β and the 23 positions drawn.
2. **The multiproofs** (`t1_merkle.vy`, `T1Merkle`): each of the four trees reaches its root from
   its distinct leaves, sorted by a generated network, with nothing left over. Each tree is one
   queue of nodes by heap index: a node's sibling is the next queued node or the wire's next
   digest, its parent goes to the back, and the walk ends at index 1.
3. **DEEP** (`t1_rows.vy`, `t1_deep.vy`, `T1Deep`): every claim and opened value below p; a
   query's one row sum against the γ serves z and gz.
4. **FRI** (`t1_fri.vy`, `t1_last.vy`, `T1Fri`): each fold an inverse DFT of eight values and
   Horner in β / x, reduced lazily; the last fold equals the 32 coefficients of the last layer at
   its point.
5. **The composition identity at z**: H(z) from the two Poseidon2 lanes and the other transitions,
   the 251 row rules in four parts, the 14 periodic columns in barycentric form and the divisors in
   two batch inversions equals the chunks at z^(n - q - 1).

The work is split into part contracts for the 24,576-byte code limit: 17 in Vyper, 15 calls to 14
contracts in Yul (`T1Deep` carries the transcript too, so its second call is warm). The top
contract holds the parts' addresses as immutables and no state; `evm/tests/test_no_privilege.py`
scans every contract for storage writes, caller checks and non-static calls.

**The entry.** `t1_entry.vy` is a thin Vyper `verify` in front of the Yul verifier. It is
constructed only on a verifier whose runtime code, with its part addresses zeroed, and each part's
runtime code hash to the constants `ci/gen_vyper_entry.py` pins from compiling this tree with solc
0.8.28, its optimizer tuned for call gas (`RUNS` in `evm/tests/evm.py`). A contract answering true to any call cannot stand in for the verifier or for any part,
nor can a verifier wired to other parts, and no admitted contract holds a `SELFDESTRUCT`, so the
one check at construction holds for good (`evm/tests/test_t1_entry.py`). It calls the verifier
through an interface, so GAS is read directly before the STATICCALL, as an ERC-4337 validation
requires (ERC-7562, OP-012), and a reply that is not one ABI bool reverts.

**Generation.** The straight-line parts are written by `ci/gen_vyper_*.py` and `ci/gen_yul_*.py`
from the AIR's rules (`evm/vyper/transfer_rules.vy`, emitted by `air8`'s `emit_vyper_transfer`)
and from `spec/t1/shape.txt`, which records every count the encoding and the statement depend on
(width, chunks, queries, folds, the last layer, words, row sets, rules, where the amounts and the
asset sit). CI checks every committed part is its generator's output. The Yul parts are checked
against their Vyper counterparts' outputs, and both end to end on `spec/t1` and on tampering.

**Arithmetic.** Lazy reduction throughout: each Yul temporary carries a bound in multiples of p
(`ci/yulexpr.py`) and is reduced only where the bound requires it; a fold's outputs stay below 8p
and feed the extension products unreduced; DEEP's sums take each product inline, a coordinate of a
product of canonical values below 2^131. A row set's divisor is the polynomial `Π (X - pt)`, its
coefficients constants, evaluated at z's powers computed once.
