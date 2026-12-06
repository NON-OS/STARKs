# 25. The T1 transfer verifier on chain

`evm/vyper/t1_verifier.vy` verifies one transfer proof at the T1 set for its 66 public words, as
`stark8/src/stark/verify.rs` does, in Vyper 0.4.3. Every claim below is measured on the pinned
proof in `spec/t1` by `evm/tests/test_t1_verifier.py` on a local EVM; nothing is deployed.

## 1. The set and the proof

| parameter | value |
|---|---|
| rate | 2^-6 (LDE 2^18 over a 2^12 trace, 51 columns, 8 composition chunks) |
| queries, grinds | 26; 24 (query), 20 (commit), 20 (DEEP) |
| FRI | radix 8, three folds, 8 last-layer coefficients |
| commitments | binary Keccak trees, digests cut to 25 bytes (`stark8::hash::Keccak25`) |
| wire | compact, version 2: each distinct leaf once, one multiproof a tree |
| soundness | 101.71 bits summed, Johnson radius, BCIKS20 ([docs/22](22-format8-on-chain.md)) |

`spec/t1/proof.bin` (64,674 bytes) is written by `t1lab`'s `emit_t1_transfer`, deterministically,
with its words, every challenge drawn (`kat.txt`) and its shape. The reference verifier reads the
compact wire too (`ref/compact.py`); `python3 ref/t1.py` accepts the proof, reproduces its 141
draws and refuses a byte flipped in each part. CI runs it.

## 2. What the contract checks

1. The transcript (`t1_replay.vy`): the statement, words below p and amounts below 2^61, every
   root, claim and nonce absorbed as its wire bytes, the three grinds; it draws alpha, z, the 110
   gammas, the three betas and the 26 positions.
2. The multiproofs (`t1_merkle.vy`): each of the five trees reaches its root from its distinct
   leaves, sorted by a generated network (`t1_sort.vy`); nothing is left over.
3. DEEP (`t1_rows.vy`, `t1_deep.vy`): every claim and opened value below p; per query, the trace
   and composition rows against the gammas, over x - z and x - gz.
4. FRI (`t1_fri.vy`): each layer's value equals the fold before; each fold is an inverse DFT of
   eight values and Horner in beta / x; the last fold equals the last layer at its point.
5. The composition identity at z: H(z) from the transitions (`p2_lane0.vy`, `p2_lane1.vy`,
   `transitions.vy`), the 214 row rules (`rules_part1.vy` to `rules_part4.vy`), the periodic
   columns (`periodic_at.vy`) and the divisors (`divisors_inv1.vy`, `divisors_inv2.vy`,
   `divisors.vy`) equals the chunks at z^4069.

Sixteen part contracts hold the work, each within 24,576 bytes; `t1_verifier.vy` holds their
addresses as immutables and no state. `evm/tests/test_no_privilege.py` scans every one for storage
writes, caller checks and non-static calls. Each straight-line part is generated (`ci/gen_vyper_*`)
and CI checks the committed contract is its generator's output.

## 3. Gas, Vyper and Yul

`evm/src/T1VerifierYul.sol` is the same verifier in Yul, a measurement beside the Vyper one: the
same parts, generated from the same tables and the same constraint logic (`ci/gen_yul_*`), each
checked against its Vyper counterpart's output, end to end on `spec/t1` and on tampering.
`python3 evm/measure_t1.py` regenerates every figure here.

| part | Vyper | Yul | Vyper / Yul |
|---|---:|---:|---:|
| transcript | 202,214 | 109,077 | 1.85 |
| multiproofs, five trees | 1,044,548 | 693,760 | 1.51 |
| DEEP: row sums and values | 809,579 | 508,162 | 1.59 |
| FRI, 78 folds and the last layer | 835,442 | 745,405 | 1.12 |
| composition at z | 640,219 | 481,619 | 1.33 |
| calls between parts, the proof's copy | 177,858 | 143,391 | |
| **E, one verify call** | **3,709,860** | **2,681,414** | **1.38** |

The call's calldata is 66,884 bytes, 2,238 of them zero. At EIP-7623 the transaction costs
21,000 + max(4z + 16n + E, 10z + 40n): **4,774,148** gas in Vyper, **3,745,702** in Yul; execution
binds, not the floor. Vyper is more than 15% over Yul, so both are reported.

The cost is Vyper's, not the arithmetic's. Every dynamic array index is bounds-checked and every
`+` and `*` overflow-checked, so the parts use unchecked operations with their bounds written
beside them, scalar locals in place of arrays, and constant indices wherever the code can be
generated. The Yul parts read the proof from calldata and keep temporaries at constant memory
addresses; the long ones compile by the legacy pipeline, since the IR optimizer spills their
values to memory, and the longest without the optimizer.

## 4. The prover

The pinned statement proves in 8.45 s on one thread and 5.37 s on four, with a 49 MB peak, on a
4-core machine. The grinds search every core for the least nonce (`stark8::grind`), so a proof's
bytes do not depend on the core count; CI reproduces `spec/t1` at one thread and at four. The rest
of the prover runs on one core, about 4.2 s; a grind's time is the statement's luck, about 2^24 +
4 2^20 Keccak calls expected, divided among the cores.

## 5. Against T1

T1 asks for one transfer in one transaction under 600,000 gas at 100 provable bits. At this set
the calldata alone costs 1,043,288 gas (16 a nonzero byte, 4 a zero byte), so 600,000 is out of reach for any verifier
of this proof; [docs/22](22-format8-on-chain.md) measures the byte floor across the levers and
[docs/24](24-transfer-air.md) records the rejected ones.

## 6. Reproduce

    python3 ref/t1.py
    python3 evm/measure_t1.py target/release/emit_t1_transfer
    cd evm/tests && python -m pytest -q -s test_t1_verifier.py test_t1_yul.py
