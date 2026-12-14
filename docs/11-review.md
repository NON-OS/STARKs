# 11 The adversarial review of December 2026

In December 2026 this repository, the pool (NON-OS/shielded-pool) and the wallet
(NON-OS/lonewolf-wallet) were reviewed as an attacker would review them. The review was
read-only: it sent no transaction to any public chain. It worked against the live contracts,
local builds, anvil on 127.0.0.1 and a read-only fork of mainnet. It is not an external audit by
a firm. It found 23 issues, NS-01 to NS-23. This page lists every one and sets out those of this
repository: what was found, what was done and the check that now holds it.

No issue let anyone take funds from the live pool. The one critical issue, NS-01, is a gap in the
verifier that the live pool closes with its own check. No contract was redeployed.

## 11.1 All findings

| ID | What | Where | Severity | Status |
|---|---|---|---|---|
| NS-01 | The verifier accepts a proof that spends one note twice | here | Critical | Blocked by the live pool; the verifiers generated here refuse it, 11.2 |
| NS-02 | A JSON parser differential defeats the two-node check | wallet | High | Fixed in the wallet |
| NS-03 | `balance` asks both accounts of a wallet at the same node first | wallet | High | Fixed in the wallet |
| NS-04 | The published mainnet cycle is linkable on chain | operations | Medium | Stated in the pool |
| NS-05 | A changelog line said the AIR refuses equal nullifiers | here | Medium | Corrected, 11.2 |
| NS-06 | The documented mainnet self-check aborted on the live pool | pool | Low | Fixed in the pool |
| NS-07 | With the hash terms the bound is 139.5 to 139.6 bits, not 140.2 | here | Info | Corrected and proved, 11.3 |
| NS-08 | The one-bit-flip count is 564,288, not 560,928 | here | Info | Corrected and measured, 11.4 |
| NS-09 | Verification gas differs by Foundry version | here | Info | Both stated, 11.4 |
| NS-10 | The out-of-domain degree is 16,438, not 16,384 | here | Info | Corrected in Lean, 11.3 |
| NS-11 | The superseded pool still holds funds | operations | Info | Stated in the pool |
| NS-12 | 111 DEEP coefficients, not 110 | here | Info | Corrected |
| NS-13 | The README listed the superseded deployment as live | here | Info | Corrected |
| NS-14 | Soundness prose said m = 6; the code uses m = 5 | here | Info | Corrected, 11.3 |
| NS-15 | Wallet hardening: memory, Tor probe, commit signatures | wallet | Info | Partly fixed in the wallet |
| NS-16 | The wallet log parser reads past the result array | wallet | Info | Closed in the wallet |
| NS-17 | Receipt, fee and nonce reads have no second opinion | wallet | Info | Answered in the wallet |
| NS-18 | Single-node mode turns off the integrity checks | wallet | Info | Fixed in the wallet |
| NS-19 | Anyone can keep pending transfers stale for gas alone | pool | Low | Stated in the pool |
| NS-20 | An operation naming a queue slot can be front-run | pool | Info | Liveness only |
| NS-21 | Fixed 4,000,000 verifier gas; 1.80 times headroom | pool | Info | Stated in the pool |
| NS-22 | A token issuer can freeze the pool balance of its token | pool | Info | Stated in the pool |
| NS-23 | The note binding floor is about 128 bits | here | Info | Stated, 11.5 |

The pool findings are set out in NON-OS/shielded-pool `docs/review.md`, the wallet findings in
NON-OS/lonewolf-wallet `docs/review.md`.

## 11.2 NS-01 and NS-05: one note spent twice

**Found.** The transfer AIR proves that each nullifier is derived from its note. It does not
prove that the two nullifiers differ. A prover can therefore spend one note in both inputs, and
the verifiers, which check the AIR and nothing more, accepted it. A changelog line said the AIR
refused equal nullifiers; it did not (NS-05).

**Why the live pool is safe.** The pool refuses a transfer whose two nullifiers are equal before
it spends anything (`transfer.vy:80`, `assert w[sr.NF0] != w[sr.NF1], "spent"`), and it refuses
any nullifier already spent. A note spent twice in one transfer never reaches the verifier with
the pool behind it.

**Done here.** Every verifier generated here now refuses two equal nullifiers on its own, so no
integrator depends on a pool check:

- the Yul replay (`ci/gen_yul_replay.py`, `evm/src/T1Replay.sol`, `evm/src/T2Replay.sol`), at
  80 gas;
- the Vyper replay (`evm/vyper/t1_replay.vy`) and the entries, whose code-hash pins move with it;
- the Python reference (`ref/transfer_air.py`);
- the Rust AIR, whose `TransferAir::new` refuses public words with equal nullifiers.

The AIR itself is unchanged, so the pinned proofs and every other figure stay as they were.

**The vector.** `spec/t2-same-note` is a real T2 proof of one ETH note of 500 spent in both
inputs, made by `emit_t2_same_note` with the nullifier check left out (feature `forge`, never in
a release build). The native engine accepts it, as the AIR allows; every verifier must refuse it.
It is 70,536 bytes and rebuilt byte for byte by `tools/check.sh`.

**Held by.**

| check | before the fix | now |
|---|---|---|
| `test_the_yul_verifier_refuses_one_note_spent_twice` | fails: the proof is accepted | passes |
| `equal_nullifiers_are_refused` (`air8/tests/same_note.rs`) | passes | passes |
| `diff -r spec/t2-same-note` in `tools/check.sh` | no vector | identical |

## 11.3 NS-07, NS-10 and NS-14: the soundness figures

- **NS-07.** The protocol rounds sum to 141.45 bits. Adding the Keccak collision terms of the
  Merkle trees and the transcript gives 139.5 to 139.6 bits, not 140.2. The theorem
  `Shield.T2.t2_with_the_hash` proves both bounds by `decide`, with no axiom.
- **NS-10.** The out-of-domain round charges a polynomial of degree 8 (2^11 - 1) + 61 + 1 =
  16,438; the Lean file said 16,384. `Shield.T2.oodDegree` is now 16,438 and
  `the_constants_are_the_set` derives it from the set. `stark_params` charges d · n = 16,384, a
  difference of 0.005 bits in a round 36 bits above the binding one: no published figure moves.
- **NS-14.** The prose said the agreement parameter is m = 6, giving 141.19 bits. The tool uses
  m = 5 and prints 141.45. The prose now says m = 5.

Checked: `lake build`, `ci/check_axioms.py` (70 theorems, none over propext and Quot.sound).

## 11.4 NS-08 and NS-09: the measured record

- **NS-08.** The pinned T2 proof is 70,536 bytes, 564,288 bits. `target/release/redteam_t2 1`
  flipped each alone through the full verifier: 564,288 refused, 0 accepted, 421 s on 4 threads
  of a 4-vCPU Intel Xeon at 2.10 GHz. `tools/check.sh` runs every 64th, 8,817.
- **NS-09.** The same verify transaction measured 3,464,094 gas on anvil 1.5.1 and 3,466,782 on
  Foundry 1.10.1. Each figure now names its version ([06-gas.md](06-gas.md) section 6.11). With the
  equal-nullifier check the generated verifier measures 3,466,862 on Foundry 1.10.1; 300 forged
  transactions, 300 reverted, 0 accepted (`NONOS_SET=t2 python evm/redteam_chain.py --forged 300`).

## 11.5 NS-23: the floor of the system

Commitments, nullifiers and tree nodes are Poseidon2 digests of four Goldilocks limbs, about 256
bits, so a collision costs about 2^128. That is below the 141.4 bits of the proof, and it is the
security of the system as a whole: 128 bits. [03-soundness.md](03-soundness.md) section 3.4 states
it. It rests on the published security of Poseidon2.

## 11.6 What the review did not cover

- The proximity-gap bound used for the DEEP and fold rounds is BCIKS20 Theorem 1.6, applied as
  the paper states it; the review did not derive the theorem again. Those rounds sit more than 2
  bits above the binding query round.
- The algebraic security of Poseidon2 was assumed; its implementation was checked.
- Side channels beyond [09-constant-time.md](09-constant-time.md) were not examined.

## 11.7 The second review

A second review in December 2026 tried nine targets against the live contracts on a local fork
of mainnet, by `eth_call` only: calldata and ABI differentials, the binding of every value the
pool reads, the Poseidon2 bytecode against the reference (205,120 cases, 0 mismatches), the
ERC-4337 path, accounting with hostile tokens, exhaustion, the transcript of the deployed
verifier, the spec against the code, and the wallet and its supply chain. Its verdict: the funds
in the pool cannot be taken, minted or frozen, and the pool accepts no false statement, on the
soundness of the verifier. It found five new issues, none of them a loss for a holder of ETH,
NOX or any well behaved token:

| ID | What | Where | Severity | Status |
|---|---|---|---|---|
| P2-01 | The verifier ignores bytes after the proof | STARKs | Info | By design; the entry and the pool bind the exact size |
| P2-02 | The raw Poseidon2 `commit` hashes a note of value 0 | STARKs | Info | The pool refuses value 0 before the call |
| P2-03 | Gasless withdrawals proved at one count cannot share a bundle | pool | Low | Liveness only; the face of NS-19 in ERC-4337 |
| P2-04 | A token that moves value yet returns false is paid twice | pool | Low | Only holders of that one hostile token |
| P2-05 | The exit reserve is finite | pool | Low | About 2^20 valid proofs and 3,700 ETH of gas to reach |

**P2-01.** `verify(bytes,uint256[80])` reads the proof at its offset and length and the 80 words,
and nothing else; bytes after the proof are never read, so they cannot change the statement. A
contract cannot refuse them: Vyper sends the whole buffer of a `Bytes[100000]` argument, 102,628
bytes of calldata for any proof (measured with titanoboa), so the entry and the pool call the
verifier with bytes after the proof every time. Both bind the exact calldata themselves: the
entry asserts `len(msg.data) == 2628 + n + pad` and the zero padding, and the pool hashes the
exact call and asserts its size (`check.vy`, `shape`). One calldata stands for one proof at the
entry and at the pool, which are the only doors to the verifier that move value.

**P2-02.** The Poseidon2 contract checks each input against its width (`v` below 2^61, limbs below
2^56, 2^56 and 2^48, lanes below p) but not `v > 0`. A commitment is a pure hash; the pool
refuses a value of 0 before it calls it (`pay.vy`, `assert units > 0`), so no note of value 0 is
made through the pool.

## 11.8 How to check

```bash
tools/check.sh
```

```bash
NONOS_SET=t2 python3 -m pytest -q evm/tests/test_t1_yul_verifier.py
```

```bash
target/release/redteam_t2 1
```
