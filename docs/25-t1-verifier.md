# 25. The T1 transfer verifier on chain

`evm/vyper/t1_verifier.vy` verifies one transfer proof at the T1 set for its 66 public words, as
`stark8/src/stark/verify.rs` does, in Vyper 0.4.3. Every claim below is measured on the pinned
proof in `spec/t1` by `evm/tests/test_t1_verifier.py` on a local EVM; nothing is deployed.

## 1. The set and the proof

| parameter | value |
|---|---|
| rate | 2^-6 (LDE 2^18 over a 2^12 trace, 51 columns, 8 composition chunks) |
| queries, grinds | 26; 24 (query), 20 (commit), 20 (DEEP) |
| FRI | radix 8, two folds, 64 last-layer coefficients (final degree 2^6) |
| commitments | binary Keccak trees, digests cut to 25 bytes (`stark8::hash::Keccak25`) |
| wire | compact, version 2: each distinct leaf once, one multiproof a tree |
| soundness | 101.708 summed bits, Johnson radius, BCIKS20, proved in Lean (`lean/Shield/T1.lean`, `t1_summed_bits`, no axioms); every grind one nonce and credited in full |

`spec/t1/proof.bin` (58,410 bytes) is written by `t1lab`'s `emit_t1_transfer`, deterministically,
with its words, every challenge drawn (`kat.txt`) and its shape. The reference verifier reads the
compact wire too (`ref/compact.py`); `python3 ref/t1.py` accepts the proof, reproduces its 90
draws and refuses a byte flipped in each part. CI runs it.

## 2. What the contract checks

1. The transcript (`t1_replay.vy`): the statement, words below p and amounts below 2^61, every
   root, claim and nonce absorbed as its wire bytes, the three grinds; it draws alpha, z, the 59
   gammas and delta, the two betas and the 26 positions.
2. The multiproofs (`t1_merkle.vy`): each of the four trees reaches its root from its distinct
   leaves, sorted by a generated network (`t1_sort.vy`); nothing is left over.
3. DEEP (`t1_rows.vy`, `t1_deep.vy`): every claim and opened value below p; per query, the trace
   and composition rows against the gammas, over x - z and x - gz.
4. FRI (`t1_fri.vy`, `t1_last.vy`): each layer's value equals the fold before; each fold is an
   inverse DFT of eight values and Horner in beta / x; the last fold equals the last layer, its 64
   coefficients below p, at its point.
5. The composition identity at z: H(z) from the transitions (`p2_lane0.vy`, `p2_lane1.vy`,
   `transitions.vy`), the 214 row rules (`rules_part1.vy` to `rules_part4.vy`), the periodic
   columns (`periodic_at.vy`) and the divisors (`divisors_inv1.vy`, `divisors_inv2.vy`,
   `divisors.vy`) equals the chunks at z^4069.

Seventeen part contracts hold the work, each within 24,576 bytes; `t1_verifier.vy` holds their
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
| transcript | 109,712 | 50,875 | 2.16 |
| multiproofs, 4 trees | 883,264 | 422,977 | 2.09 |
| DEEP: row sums and values | 631,420 | 330,562 | 1.91 |
| FRI, 52 folds and the last layer (64 coefficients) | 689,349 | 417,883 | 1.65 |
| composition at z | 589,427 | 383,358 | 1.54 |
| calls between parts, the proof's copy | 171,527 | 108,547 | |
| **E, one verify call** | **3,074,699** | **1,714,202** | **1.79** |

The call's calldata is 60,612 bytes, 2,185 of them zero. At EIP-7623 the transaction costs
21,000 + max(4z + 16n + E, 10z + 40n): **4,039,271** gas in Vyper, **2,678,774** in Yul; execution
binds, not the floor. Vyper is more than 15% over Yul, so both are reported. The floor binds once
E is at most 1,415,358; [28-gas-floor.md](28-gas-floor.md) measures the distance opcode by opcode.

The cost is Vyper's, not the arithmetic's. Every dynamic array index is bounds-checked and every
`+` and `*` overflow-checked, so the parts use unchecked operations with their bounds written
beside them, scalar locals in place of arrays, and constant indices wherever the code can be
generated. The Yul parts read the proof from calldata and keep temporaries at constant memory
addresses; the long ones compile by the legacy pipeline, since the IR optimizer spills their
values to memory, and the longest without the optimizer.

The final degree is 2^6, not 2^3: one fold fewer removes a tree, its 26 openings and its
multiproof, and the last layer's 56 extra coefficients cost 1,344 bytes; the proof shrinks from
64,674 bytes to 58,660, E by 115,952 gas in Vyper and 178,176 in Yul, at the same 101.71 bits. The
last layer is three sums over its point's powers, unrolled at constant indices and reduced
once: four coefficients a term, y^j (c_j + y c_(j+1) + y^2 c_(j+2) + y^3 c_(j+3)), so one
multiplication by y^4 serves four coefficients (each term is below 2^194, the sum below 2^199).

A fold's inverse DFT is reduced lazily: a sum is a plain add, a difference adds the multiple of p
above its subtrahend, only a twiddle's product is reduced, and every output stays below 8p, which
the extension multiplications of the Horner in r that follows take unreduced. In Yul the first
butterflies read the leaf from calldata and check each value below p, so the leaf is not copied.
DEEP's sums take each extension product inline and unreduced: a coordinate of a product of
canonical values is below 2^131, the 110 claims' sum below 2^138, a row's below 2^136. A row's
sum against the gammas serves z and gz alike, since the gz terms are weighted by delta times the
same gammas ([27-deep-delta.md](27-deep-delta.md)): one sum a query instead of two.

A row set's divisor, the product of z - pt over its points, is the polynomial prod (X - pt), whose
coefficients are field constants, evaluated at z: z's powers are computed once and each divisor is
three lazy sums of base-by-extension products, three multiplications a term instead of nine. In
Yul every sum and difference of the composition is reduced lazily, each temporary carrying a bound
in multiples of p (`ci/yulexpr.py`).

Each tree's multiproof is one queue of nodes by heap index (2^d + i): a node's sibling is the next
queued node or the wire's next digest, the parent goes to the back, and the walk ends at index 1.
Its 1,259 compressions are the proof's; what the queue removes is the bookkeeping around them, a
pass a level and a bound a read (one length check at the end bounds them all). The query keys
are sorted by Batcher's network pruned to 26 keys, 147 compare-exchanges, and trees of one depth
share the sort. In Yul each queued node is two words, its digest masked as it is queued and its
heap index, so neither is masked apart on a read.

## 4. The prover

The pinned statement proves in 11.80 s on one thread, 3.32 s on four and 3.89 s on eight, with a
49 MB peak, on a 4-core machine (eight threads oversubscribe it). With the `std` feature (or its
alias `parallel`) the prover runs on every core: the grinds search for the least nonce
(`stark8::grind`), and the trace and composition commitments, the quotient over the evaluation
domain, DEEP over L and every Merkle level are computed a coset or a block at a time on separate
threads and joined in order (`stark8::par`). Each piece is independent work, so a proof's bytes do
not depend on the thread count; CI reproduces `spec/t1` at one thread and at four. A grind's time is
the statement's luck: about 2^24 + 3 2^20 Keccak calls are expected, divided among the cores, and
this statement's least nonces took 21.2M (its query nonce is 20,110,768).

| threads | measured, this statement | expected, any statement |
|---:|---:|---:|
| 1 | 11.80 s | 11.4 s |
| 4 | 3.32 s | 3.1 s |
| 8 (4 cores) | 3.89 s | 3.1 s |

The expected column is the prover without grinds (`t1_row` at grinds 0: 3.85 s on one thread, 1.23 s
on four) plus the expected 19.92M Keccak calls (2^24 + 3 2^20) at about 2.64M a second a core,
divided among the cores; past the core count, threads add nothing.

## 5. Against T1

T1 asks for one transfer in one transaction under 600,000 gas at 100 provable bits. At this set
the calldata alone costs 947,728 gas (16 a nonzero byte, 4 a zero byte), so 600,000 is out of reach for any verifier
of this proof; [docs/22](22-format8-on-chain.md) measures the byte floor across the levers and
[docs/24](24-transfer-air.md) records the rejected ones.

## 6. Reproduce

    python3 ref/t1.py
    python3 evm/measure_t1.py target/release/emit_t1_transfer
    cd evm/tests && python -m pytest -q -s test_t1_verifier.py test_t1_yul.py
