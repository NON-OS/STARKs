# 10. Claims, each against its evidence

Six claims made of this work in public, each with a verdict, the public file and line that carries
it, and the command that checks it. Files of NON-OS/STARKs are cited at `2448b03`, files of
NON-OS/shielded-pool at `509b190`, unless a line names `68d5dda`, the T1 set at 2q + 7 random
rows; no later commit moves the cited lines. Nothing here is deployed on a public chain (claim 5).

| claim | verdict |
|---|---|
| 1. No trusted setup | holds, with the assumptions of 10.1 |
| 2. One transaction verifies the STARK itself | holds |
| 3. No operator in the pool | holds, with one fixed fee receiver (10.3) |
| 4. No relayer needed | holds, with what a submitter shows (10.4) |
| 5. What exists today | as listed in 10.5 |
| 6. A T1 proof is zero knowledge | holds at 2q + 7 random rows, with the entropy of 10.6 |

## 10.1 No trusted setup

Holds, with these assumptions. The proof system is a hash-based STARK over the Goldilocks field:
no pairing curve, no structured reference string, no ceremony (`README.md:8`). Its soundness,
100.24 summed bits for the T1 transfer, rests on the assumptions of
`docs/03-soundness.md:57-75`, each named there:

- Keccak-256 as a random oracle for Fiat-Shamir, the leaf salts and the grinds; a 25-byte digest
  binds while no collision is found, about 2^100 evaluations (`docs/03-soundness.md:68-69`);
- proximity gaps up to the Johnson radius (BCIKS20) with m = 64 (`docs/03-soundness.md:70-72`);
- DEEP with its extra challenge δ, charged as two lines under BCIKS20 correlated agreement: an
  argument written out in `docs/03-soundness.md:59-67`, not a Lean theorem, and the first item
  to audit (`README.md:36`);
- a grind credits its bits against a prover who draws again after it
  (`docs/03-soundness.md:73-75`, `Shield.T1.Grind.credit`).

Lean decides the arithmetic of the sum with no axiom beyond its own (`lean/Shield/T1.lean:96`,
`t1_summed_bits`; `lean/Shield/Audit.lean:187` prints its axioms into the build log). That the
bound applies rests on the four items above. The capacity conjecture is not used
(`docs/03-soundness.md:70-72`).

    (cd lean && lake build)
    cargo run -p stark_params --bin soundness

## 10.2 One transaction verifies the STARK itself

Holds. The pool forwards the proof bytes to the T1 entry, which calls the Yul verifier of the
STARK (`evm/vyper/t1_entry.vy:86-100`): the FRI queries, the Merkle paths and the constraint check
run on chain, in the transaction that carries the proof. No SNARK, no recursion, no aggregation,
no second proof. On a fresh anvil chain (Foundry 1.10.1, Osaka, the rules of Ethereum mainnet) one
verify through the entry is one transaction of 2,256,628 gas (`docs/06-gas.md:3-8` at `68d5dda`),
under the Osaka cap of 16,777,216 gas a transaction (EIP-7825). `evm/redteam_chain.py` sends it,
then 1,000 forged transactions, locally before every push (the job of
`.github/workflows/ci.yml:416-417`; GitHub Actions does not run in this repository).

    python3 evm/redteam_chain.py --forged 1000

## 10.3 No operator in the pool

Holds, with one fixed fee receiver. NON-OS/shielded-pool has no owner, admin, guardian, pause,
upgrade, allowlist, setter or self-destruct, and no account that can move or freeze funds of a
user (`docs/security.md:87-93`). Three checks, each in CI:

- **Sources** (`contracts/test/check_no_privilege.py:87-98`): every Vyper source of the pool and
  of the verifiers, parsed by the pinned compiler, is refused on a call to `selfdestruct`,
  `raw_call` (other than a static call, a payout bounded to 100,000 gas that cannot revert its
  caller, or a call to a partner pinned by code hash), `create_minimal_proxy_to`,
  `create_forwarder_to`, `create_copy_of` or `create_from_blueprint`; on `tx.origin`; on
  `msg.sender` compared with a contract-wide value; and on any external function or contract-wide
  variable whose name holds, in any case, `owner`, `admin`, `governor`, `governance`, `guardian`,
  `timelock`, `operator`, `pause`, `unpause`, `paused`, `upgrade`, `implementation`, `migrate`,
  `kill`, `destroy`, `whitelist`, `allowlist`, `blacklist` or `denylist`, starts with `set_`,
  `setX`, `renounce` or `transfer_own`.
- **Bytecode** (`contracts/test/test_privilege.py:30-32, 54-55`): the runtime code of the pool,
  walked opcode by opcode, holds none of `DELEGATECALL`, `CALLCODE`, `CREATE`, `CREATE2`,
  `SELFDESTRUCT` or `ORIGIN`; each verifier contract holds none of these nor `SSTORE`, `TSTORE`,
  `CALLER` or `CALL`.
- **The ABI** (`contracts/test/test_trust.py:31-49`): the state-changing entries are exactly
  `settle`, `pay`, `claim`, `send_fees`, `validateUserOp` and `stake`; none answers to a caller,
  but `validateUserOp` takes calls from the EntryPoint alone, a contract pinned by code hash, as
  ERC-4337 requires.

The scans search names and opcodes, not 4-byte selectors: a selector names a function, and the
ABI check lists every function that can change state.

The condition: a fee of 0.3% (`contracts/src/fee.vy:16`, a constant) accrues to `FEE_RECEIVER`,
an address fixed at deployment (`contracts/src/exits.vy:26`). Anyone may call `send_fees`, which
pays the accrued fees to that address and nowhere else (`contracts/src/exits.vy:56-64`). No call
changes the rate or the receiver, and the receiver holds no power over the pool.

    python3 contracts/test/check_no_privilege.py contracts/src/*.vy
    cd contracts/test && python3 -m pytest -q test_privilege.py test_trust.py

## 10.4 No relayer needed

Holds, with what a submitter shows. Every entry is open to any account, and one user alone, all
others gone, deposits, pays, transfers, withdraws and claims (`contracts/test/test_trust.py:52`).
Two routes:

- **`settle` from any address.** Any account sends the transfer and pays its gas; the record names
  a payee for its relay and tip, so a third party may send it for that fee, and the user may send
  it alone. The sender of the transaction is public: whoever pays the gas shows that address, its
  funding and the time, beside the public fields of every transfer (the nullifiers, the inserted
  queue indices, relay, tip, any deposit or withdrawal). The spent notes, their values and the
  recipients stay hidden (`docs/security.md:66-76`).
- **ERC-4337, withdrawals.** A withdrawal is a user operation whose sender is the pool and whose
  gas is paid from the note: its relay must cover the maximum cost of the operation
  (`contracts/src/ShieldedPool.vy:142-146`). Any public bundler, or the holder calling the
  EntryPoint, submits it (`README.md:5-9`); the transaction sender is that bundler, so no
  account of the user appears on chain (`docs/security.md:95-98`). The bundler is not trusted:
  the pool checks the proof and every field itself, and a bundler can only include or decline
  the operation. Against the network, the privacy of the user rests on how the submission
  reaches a bundler.

A private transfer with no withdrawal has no 4337 route (`contracts/src/ShieldedPool.vy:142`,
withdrawals only): it goes by `settle`, from the address of the user or of a third party paid
by its relay.

    cd contracts/test && python3 -m pytest -q test_trust.py test_account_real.py

## 10.5 What exists today

| what | figure | file and line | command |
|---|---|---|---|
| public repositories | NON-OS/STARKs, NON-OS/shielded-pool | | |
| proven soundness of T1 | 100.24 summed bits | `docs/03-soundness.md:33`, `lean/Shield/T1.lean:96` | `(cd lean && lake build)` |
| every single-bit flip of the pinned proof, native | 413,008, 0 accepted | `.github/workflows/ci.yml:351` | `target/release/redteam bitflip spec/t1/proof.bin spec/t1/words.json` |
| the same through the wasm verifier | 413,008, 0 accepted | `nox_verify_wasm/README.md` at `68d5dda` (the module against the native verifier) | `node nox_verify_wasm/js/flips.mjs ...` |
| the same through the pool verifier on revm | 417,808, 0 accepted, at the previous pin (2q + 2) | | |
| wasm against native, fuzz corpus | 385 cases, the same verdict on each | `nox_verify_wasm/README.md` | `python3 ci/corpus_cases.py DIR` |
| forged transactions on a chain | 1,000 a proof, 0 accepted, at the previous pin; at 2q + 7 the local run before the push | `docs/06-gas.md:162-171` at `68d5dda` | `python3 evm/redteam_chain.py --forged 1000` |
| fuzz, one hour a target | `npw1` 5,471,714 runs, `nsk1` 425,067, `decode_t1` 697,101; then `npw1` 2,535,372, `nsk1` 292,260; 0 crashes | commits `5ce8878`, `c154995` | `cargo +nightly fuzz run decode_t1 -- -max_total_time=3600` |
| one verify on mainnet rules | 2,256,628 gas, one transaction | `docs/06-gas.md:3-8` at `68d5dda` | `python3 evm/redteam_chain.py --forged 1000` |
| deployed on a public chain | nothing | NON-OS/shielded-pool `docs/deployment.md:3-4` | |

The pool verifier on revm: pyrevm 0.3.7 over the Yul verifier behind the entry at
NON-OS/shielded-pool `8363378`, every flip of `spec/t1/proof.bin`, the pinned proof accepted
first; the run is not in CI. The whole transfer and withdrawal on mainnet rules are in
NON-OS/shielded-pool `docs/gas.md`. Nothing is deployed: every script of both repositories runs
against a local node, and none signs or sends to a public network.

## 10.6 A T1 proof is zero knowledge

Holds for proofs at the T1 set: the transfer the pool verifies, and what the wallet prover
(`nox_prove_wasm`) and the shield device API (`shield_kit`) emit. Over F_p a trace column shows
2q + 6 values (the q queries, the q rows after them through the composition, and z and gz in
F_p^3); T1 makes the last 2q + 7 rows of every column uniform, and by Lemma U those values are
then uniform whatever the witness (`docs/04-zero-knowledge.md:9-28` at `68d5dda`). The composition
and FRI carry their own masks (section 4.1), the leaves their salts (section 4.2). It rests on the
entropy the caller gives the prover (section 4.4), which the prover clears after use with
everything it derives from it (`docs/09-constant-time.md`, section 9.2). Before `68d5dda` the set took 2q + 2 rows, four
values a column short (NKA-2026-168); the proofs pinned then carry the public example witness and
a test witness; no user proof was made. Format 8 keeps 2q + 2 and is not zero knowledge: it
carries public statements only.

    cargo test --release -p stark8 --test zk_rank
    cargo test --release -p t1lab --test zk_leak
