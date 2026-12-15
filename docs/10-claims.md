# 10. Claims, each against its evidence

Six claims made of this work in public, each with a verdict, the file and test that carry it, and
the command that checks it. Files of NON-OS/STARKs are cited as they are in the commit that holds
this page, files of NON-OS/shielded-pool as they are on its main branch; a test is named by its
function, which a line number would not survive. The T2 verifier, generated from `875988c`, is
deployed on Ethereum mainnet with the pool (claim 5).

| claim | verdict |
|---|---|
| 1. No trusted setup | holds, with the assumptions of 10.1 |
| 2. One transaction verifies the STARK itself | holds |
| 3. No operator in the pool | holds |
| 4. No relayer needed | holds, with what a submitter shows (10.4) |
| 5. What exists today | as listed in 10.5 |
| 6. A T2 proof is zero knowledge | holds at 2q + 7 random rows, with the entropy of 10.6 |

Each claim, the evidence that carries it and the command that checks it (claim 5 is the table of
10.5, one row a command):

```mermaid
flowchart LR
    C1["1. No trusted setup"] --> E1["lean/Shield/T2.lean, lean/Shield/Audit.lean<br/>ci/check_axioms.py, stark_params"]
    E1 --> K1["(cd lean && lake build)<br/>cargo run -p stark_params --bin soundness"]
    C2["2. One transaction verifies<br/>the STARK itself"] --> E2["evm/vyper/t2_entry.vy, evm/src/T2VerifierYul.sol<br/>3,466,782 gas, 300 forged reverted"]
    E2 --> K2["NONOS_SET=t2 python3 evm/redteam_chain.py --forged 300"]
    C3["3. No operator in the pool"] --> E3["test_privilege.py, test_trust.py<br/>of NON-OS/shielded-pool"]
    E3 --> K3["cd contracts/test && python3 -m pytest -q<br/>test_privilege.py test_trust.py"]
    C4["4. No relayer needed"] --> E4["test_trust.py::test_one_user_alone<br/>settle from any address, ERC-4337 withdrawals"]
    E4 --> K4["cd contracts/test && python3 -m pytest -q<br/>test_trust.py test_account_real.py"]
    C5["5. What exists today"] --> E5["the rows of 10.5: Lean sums, redteam_t2,<br/>redteam_chain.py, ci/corpus_cases.py"]
    E5 --> K5["the command of each row"]
    C6["6. A T2 proof is zero knowledge"] --> E6["Lemma U, 60 of 60 at T2, 52 of 52 at T1<br/>stark8/tests/zk_rank.rs, t1lab/tests/zk_leak"]
    E6 --> K6["cargo test --release -p stark8 --test zk_rank<br/>cargo test --release -p t1lab --test zk_leak"]
    A["assumptions of 03-soundness.md 3.4,<br/>published bounds only: Keccak as a random oracle,<br/>BCIKS20 at the Johnson radius"] -.-> C1
    EN["the entropy of the caller, cleared after use"] -.-> C6
```

## 10.1 No trusted setup

Holds, with these assumptions. The proof system is a hash-based STARK over the Goldilocks field:
no pairing curve, no structured reference string, no ceremony. Its soundness, 141.4 summed bits
for the T2 transfer (100.24 for T1), rests on the assumptions of
[03-soundness.md](03-soundness.md) section 3.4, each named there:

- Keccak-256 as a random oracle for Fiat-Shamir, the leaf salts and the grinds; at T2 every
  digest and the transcript state are 280 bits wide, so a collision takes about 2^140
  evaluations;
- proximity gaps up to the Johnson radius (BCIKS20), with m = 5 at T2; the DEEP round of every
  set, format 8, T1 and T2, draws a separate coefficient for each column at gz, so its batch is
  one affine space and BCIKS20 Theorem 1.6 applies as stated (assumption D, the argument for a
  coefficient shared by z and gz, is no longer used by any set);
- a grind credits its bits against a prover who draws again after it (`Shield.T1.Grind.credit`).

Lean decides the arithmetic of the sum with no axiom: 141.4 bits over the protocol rounds, and
with the 280-bit hash counted at `2^-140` per unit of work, 139.5 to 139.6 bits
(`Shield.T2.t2_summed_bits`, `Shield.T2.t2_with_the_hash` in `lean/Shield/T2.lean`; `lean/Shield/Audit.lean` prints the axioms
of each into the build log and `ci/check_axioms.py` refuses any beyond propext and Quot.sound).
That the bound applies rests on the three items above. The capacity conjecture carries no bit.

    (cd lean && lake build)
    (cd lean && lake env lean Shield/Audit.lean) | python3 ci/check_axioms.py
    cargo run -p stark_params --bin soundness

## 10.2 One transaction verifies the STARK itself

Holds. The pool forwards the proof bytes to the T2 entry (`evm/vyper/t2_entry.vy`), which calls the
Yul verifier of the STARK (`evm/src/T2VerifierYul.sol` and its parts): the FRI queries, the Merkle
paths and the constraint check run on chain, in the transaction that carries the proof, with nothing
between the proof and the verifier. On a local anvil (Foundry 1.10.1, 127.0.0.1) one
verify of the pinned T2 proof through the entry is one transaction of 3,466,782 gas, under the
cap of 16,777,216 gas a transaction (EIP-7825); the same script then sends 300 forged
transactions, all reverted ([06-gas.md](06-gas.md) section 6.11).

    NONOS_SET=t2 python3 evm/redteam_chain.py --forged 300

## 10.3 No operator in the pool

Holds. NON-OS/shielded-pool has no owner, admin, guardian, pause, upgrade, proxy, allowlist,
setter, fee or self-destruct, and no account that can move or freeze funds of a user. Its
checks, each in its contract suite:

- **Sources** (`contracts/test/check_no_privilege.py`, run by
  `test_privilege.py::test_the_sources_hold_no_privilege`): every Vyper source of the pool and the
  entry, parsed by the pinned compiler, is refused on a call to `selfdestruct`, an unbounded
  `raw_call`, any proxy or blueprint creation, `tx.origin`, `msg.sender` compared with a
  contract-wide value, or any external function or contract-wide variable named for a role
  (owner, admin, governor, guardian, operator, pause, upgrade, allowlist and the rest).
- **Bytecode** (`test_privilege.py::test_the_pool_bytecode_holds_no_forbidden_opcode`,
  `test_no_verifier_contract_can_write_state_or_answer_to_a_caller`): the runtime of the pool
  holds none of `DELEGATECALL`, `CALLCODE`, `CREATE`, `CREATE2`, `SELFDESTRUCT` or `ORIGIN`; the
  entry, the Yul verifier and each of its 16 parts hold none of these nor `SSTORE`, `TSTORE`,
  `CALLER` or `CALL`.
- **The ABI** (`test_trust.py::test_only_the_open_entries_change_state`): the state-changing
  entries are exactly `settle`, `pay`, `claim`, `validateUserOp` and `stake`, and the constructor
  takes the entry, Poseidon2 and EntryPoint addresses with their code hashes and nothing else.
  `test_no_entry_is_restricted_to_a_caller`: the one `msg.sender` check is that `validateUserOp`
  comes from the EntryPoint, pinned by code hash, as ERC-4337 requires.
- **The verifier code** (`test_trust.py::test_no_pool_takes_another_entry_or_verifier_code`): the
  pool refuses an entry whose code hash is not the pinned one, and the entry refuses any part or
  verifier but the pinned build (`contracts/verifier/entry.vy`).

    cd contracts/test && python3 -m pytest -q test_privilege.py test_trust.py

## 10.4 No relayer needed

Holds, with what a submitter shows. Every entry is open to any account, and one user alone, all
others gone, deposits, pays, transfers, withdraws and claims (`test_trust.py::test_one_user_alone`).
Two routes:

- **`settle` from any address.** Any account sends the transfer and pays its gas; the record names
  a payee for its relay and tip, so a third party may send it for that fee, and the user may send
  it alone. The sender of the transaction is public: whoever pays the gas shows that address, its
  funding and the time, beside the public fields of every transfer (the nullifiers, the inserted
  queue indices, relay, tip, any deposit or withdrawal). The spent notes, their values and the
  recipients stay hidden.
- **ERC-4337, withdrawals.** A withdrawal is a user operation whose sender is the pool and whose
  gas is paid from the note: its relay must cover the maximum cost of the operation
  (`contracts/src/ShieldedPool.vy`, `validateUserOp`). Any public bundler, or the holder calling
  the EntryPoint, submits it; the transaction sender is that bundler, so no account of the user
  appears on chain. The bundler is not trusted: the pool checks the proof and every field itself,
  and a bundler can only include or decline the operation. Against the network, the privacy of
  the user rests on how the submission reaches a bundler.

A private transfer with no withdrawal has no 4337 route: it goes by `settle`, from the address of
the user or of a third party paid by its relay.

    cd contracts/test && python3 -m pytest -q test_trust.py test_account_real.py

## 10.5 What exists today

| what | figure | evidence | command |
|---|---|---|---|
| public repositories | NON-OS/STARKs, NON-OS/shielded-pool | | |
| proven soundness of T2 | 141.4 summed bits, no axiom | `lean/Shield/T2.lean`, `t2_summed_bits` | `(cd lean && lake build)` |
| every single-bit flip of the pinned T2 proof, native | 564,288, 0 accepted (421 s on 4 threads, a 4-vCPU Xeon at 2.10 GHz) | `t1lab/src/bin/redteam_t2.rs` | `target/release/redteam_t2` |
| forged T2 transactions on a local chain | 300, 0 accepted | `evm/redteam_chain.py` | `NONOS_SET=t2 python3 evm/redteam_chain.py --forged 300` |
| one T2 verify through the entry, local anvil | 3,466,782 gas, one transaction | [06-gas.md](06-gas.md) section 6.11 | the same |
| proven soundness of T1, the previous set, not deployed | 100.24 summed bits, no hash term counted; with its 200-bit digests the collision term may take it just under 100 (not computed) | `lean/Shield/T1.lean`, `t1_summed_bits` | `(cd lean && lake build)` |
| proven soundness of format 8, every admitted trace length | above 100 summed bits, 100.3 to 100.4 at its caps | `lean/Shield/Format8.lean`, `format8_clears_one_hundred` | `(cd lean && lake build)` |
| wasm against native on the T1 fuzz corpus | 387 cases, the same verdict on each | `nox_verify_wasm/README.md` | `python3 ci/corpus_cases.py DIR` |
| deployed on a public chain | the T2 verifier from `875988c` and the pool, Ethereum mainnet, blocks 26,627,829 to 26,627,896 | NON-OS/shielded-pool `docs/mainnet.md` | `python3 contracts/deploy/deploy.py --rpc <node> --state contracts/deploy/mainnet.json --verify --no-stake` |

Every test of both repositories runs against a local node. Only `contracts/deploy/deploy.py` of
NON-OS/shielded-pool, run by hand, sends to a public network.

## 10.6 A T2 proof is zero knowledge

Holds for proofs at the T2 set, and at T1: both make the last 2q + 7 rows of every trace column
uniform. Over F_p a trace column shows 2q + 6 values (the q queries, the q rows after them through
the composition, and z and gz in F_p^3), and by Lemma U those values are uniform whatever the
witness once the map from the random rows to them has full rank
([04-zero-knowledge.md](04-zero-knowledge.md) section 4.1). That rank is computed for T2 (60 of
60, 27 queries) and T1 (52 of 52), and format 8, at 2q + 2, is shown four values short. The
composition and FRI carry their own masks, the leaves their salts (section 4.2). It rests on the
entropy the caller gives the prover (section 4.4), which the prover clears after use with
everything it derives from it ([09-constant-time.md](09-constant-time.md) section 9.2). Format 8
is not zero knowledge: it carries public statements only.

    cargo test --release -p stark8 --test zk_rank
    cargo test --release -p t1lab --test zk_leak
