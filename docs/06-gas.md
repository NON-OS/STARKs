# 6. Gas

The T2 verifier, the one the pool calls, is measured in section 6.11. Sections 6.1 to 6.10 are the
T1 record and the studies made on it.

Since 2026-12-14 T1 draws its own DEEP coefficient for each column at gz (docs/01 section 1.4):
the pin `spec/t1` is 51,826 bytes, and one verify through `t1_entry.vy` on a local anvil (Foundry
1.10.1, Osaka rules) costs 2,387,945 gas, `spec/t1-user` (52,501 bytes) 2,406,173; 1,000 forged
transactions each, 0 accepted (`python3 evm/redteam_chain.py --forged 1000`, with `--spec
spec/t1-user`). The figures below, up to section 6.7, were measured at the pin before, with one
coefficient a column shared by z and gz, and are not measured again.

One verify of the pinned transfer `spec/t1` (depth 26, 2q + 7 random rows) through `t1_entry.vy`,
as a transaction on Osaka rules, cost 2,256,628 gas: 858,264 for the calldata (21,000, 4 a zero
byte and 16 a nonzero byte, 2,596 zero and 51,680 nonzero) and 1,398,364 execution.
`python3 evm/redteam_chain.py --forged 1000` measures it on anvil; CI runs it on every push (`ci.yml`, job "on-chain verifier on a
local EVM"). The previous pin (2q + 2 rows, 52,226 bytes) cost 2,272,383
on anvil, as the engine note gives it. Gas does not depend on the machine.

The parts below are measured on the local EVM of titanoboa (Prague rules); nothing is deployed.
`python3 evm/measure_t1.py target/release/emit_t1_transfer` regenerates section 6.1,
`python3 evm/gas_profile.py` sections 6.2 and 6.3. Each measured call starts as a transaction does,
every account and slot cold (EIP-2929, `evm/tests/conftest.py`); `evm/tests/test_cold_calls.py`
fails if a call measured twice costs two figures.

Engine note: titanoboa had kept warm every account a deployment touched, and the entry constructor
reads the code hash of the verifier and of each part, so a verify through the entry read 37,500 low
(15 calls at 100 gas in place of 2,600). Cold, titanoboa gives 1,395,676 under Prague (at the
previous pin titanoboa and revm, pyrevm 0.3.7, agreed on 1,402,099). anvil (Foundry 1.10.1 in CI)
runs Osaka, the rules of Ethereum mainnet: EIP-7883 prices each of the four MODEXP calls, a 32-byte
base, exponent and modulus with a 64-bit exponent, at 1,008 in place of 336 (no division by 3, a
floor of 500), 2,688 more in all, which is the whole gap. `python3 evm/modexp_osaka.py [<spec dir>]`
hooks the MODEXP calls of the honest verify in titanoboa and prints the four inputs, both prices and
the Osaka E: 1,398,364 for `spec/t1`, 1,409,419 for `spec/t1-user`.

## 6.1 One verify call

Sections 6.1 to 6.3 are the figures of the depth 32 proof of an earlier pin, before the public
history; the depth 26 figures wait for a measurement on an idle named machine. Sections 6.5 and 6.6
are at the depth 26 pin.

| part | Vyper | Yul | Vyper / Yul |
|---|---:|---:|---:|
| transcript | 114,891 | 29,203 | 3.93 |
| multiproofs, 4 trees | 874,103 | 398,004 | 2.20 |
| DEEP: row sums and values | 574,191 | 275,300 | 2.09 |
| FRI, 46 folds and the last layer (64 coefficients) | 615,950 | 342,298 | 1.80 |
| composition at z | 603,329 | 327,220 | 1.84 |
| calls between parts, the copy of the proof | 168,545 | 83,857 | |
| **E, execution** | **2,951,009** | **1,455,882** | **2.03** |
| **the transaction, EIP-7623** | **3,872,569** | **2,377,442** | |

Behind `t1_entry.vy` the depth 32 figure, 1,484,439, was measured with every part warm. At the depth
26 pin, every account cold, the entry adds 66,066 to the Yul call (1,402,099 against 1,336,033): its
cold call to the verifier and its copies of the calldata.

Since EIP-7623 a transaction pays `21,000 + max(4z + 16n + E, 10z + 40n)` for z zero and n nonzero
bytes of calldata. The call carries the 55,594-byte proof and 80 words: 58,244 bytes, 2,612 zero.

| | gas |
|---|---:|
| the floor, 21,000 + 10z + 40n | 2,272,400 |
| the standard price without execution, 21,000 + 4z + 16n | 921,560 |
| E at which the floor binds, 6z + 24n | 1,350,840 |
| E of the Yul verifier | 1,455,882 |

No verifier of this proof can cost less than the floor. The Yul verifier is 105,042 gas above it;
below the floor only the bytes of the proof count, at 40 gas a nonzero byte.

## 6.2 Where it goes

Every opcode is charged to the part contract running it, memory expansion and Keccak words
included; the charge of a call itself goes to the caller. Four MODEXP calls (EIP-2565, 336 each; 1,008 each
under Osaka, EIP-7883) are the field inversions.

| part | Keccak | field | calldata | memory | stack, ALU, control | calls, MODEXP | total |
|---|---:|---:|---:|---:|---:|---:|---:|
| verifier frame, 15 calls | 0 | 1,692 | 23,045 | 11,218 | 11,350 | 36,500 | 83,805 |
| transcript | 5,388 | 25 | 2,244 | 1,445 | 20,153 | 0 | 29,255 |
| multiproofs | 56,154 | 0 | 13,520 | 33,153 | 295,177 | 0 | 398,004 |
| DEEP | 0 | 46,607 | 23,767 | 9,050 | 195,440 | 436 | 275,300 |
| FRI | 0 | 55,016 | 4,870 | 36,913 | 245,499 | 0 | 342,298 |
| composition at z, 11 parts | 0 | 77,086 | 26,520 | 62,475 | 159,831 | 1,308 | 327,220 |
| **all** | **61,542** | **180,426** | **93,966** | **154,254** | **927,450** | **38,244** | **1,455,882** |

"Field" is `MULMOD`, `ADDMOD`, `MUL` and `MOD`; "calldata" `CALLDATALOAD` and `CALLDATACOPY`;
"memory" `MLOAD`, `MSTORE`, `MCOPY` and return data; "calls" `STATICCALL`, cold at 2,600 for
each part contract and warm at 100 for the second call to `T1Deep` and for MODEXP.

The row "all" of the table, by kind of opcode:

```mermaid
pie showData
    title T1 Yul verifier, depth 32 pin, E 1,455,882 gas by kind
    "Keccak" : 61542
    "field" : 180426
    "calldata" : 93966
    "memory" : 154254
    "stack, ALU, control" : 927450
    "calls, MODEXP" : 38244
```

The work itself is the hashing (61,542), the field arithmetic (180,426), the calls (36,900) and
MODEXP (1,344): 280,212 gas, 19% of E. The rest is the stack, memory and calldata traffic
straight-line Yul needs around each field operation and each hash.

## 6.3 How the code is shaped for it

- Every part is straight-line where it can be: the trees written out with their depths, leaf widths
  and root offsets constant; the folds with the layer constant in every offset; the last layer
  four coefficients a term, `y^j (c_j + y c_(j+1) + y^2 c_(j+2) + y^3 c_(j+3))`, a quarter of the
  reductions; z^stride and the Horner of the chunks written out.
- Memory, whose cost is quadratic, stays small: each composition part reuses its slots by liveness
  and inlines every temporary read once (`YulCode.compact`); the buffer of the proof starts past
  the packed outputs of the parts; each part returns its static arrays straight from assembly.
- The queue entry of a multiproof is two words, its digest masked once as it is queued and its heap
  index, so neither is masked apart on a read.
- z outside F_p is off the trace domain and the coset (every 2^k-th root of unity of F_p^3 lies in
  F_p), so its powers are tested only for z in F_p.
- The public words are checked straight-line into one flag.

An EIP-2930 access list naming the 14 contracts makes each first call warm for 2,400 up front:
100 saved a contract, 1,400 in all.

## 6.4 A public pay

`evm/src/Poseidon2.sol` (generated by `ci/gen_yul_poseidon2.py`): one permutation 16,069 gas. A
pool computing cm on chain for a public payment calls `commit(t, v, asset)`, one permutation and
the range checks of the value and the limbs: 15,784 gas (`evm/tests/test_poseidon2_yul.py`).

## 6.5 Measured and dropped

Each on the pinned transfer `spec/t1` at a commit before the public history (E 1,358,187), on
titanoboa with `evm/gas_profile.py`. A cut that saves little and adds code to a verifier is dropped.

| change | measured | why dropped |
|---|---:|---|
| the fold DFT on stack variables, not memory slots | E -1,812: memory -12,311, stack shuffles +10,082 | legacy codegen turns the slots into DUP and SWAP |
| the same, a twiddle-free butterfly with no temporary | E +7,866 | worse |
| a branchless sibling select in the multiproof walk | T1Merkle +25,648 | both reads paid on every step |
| the last layer at 8 or 16 coefficients a term, not 4 | no build | stack too deep |
| the solc optimizer on the straight-line parts | no build | solc out of memory (T1Rest); T1Lane0 38,095 bytes, past EIP-170 |
| via-IR for T1Deep | E 1,804,426, +441,823 | worse |
| one contract for two parts | -2,500 a merge | every part is above 12 KB; one pair fits 24,576 bytes |
| further walk steps (index arithmetic, masks) | about 10 gas a node, estimated | the same trade as the DFT |

Wider trees were counted rather than built: the walk of `stark8::multiproof::len` on the 23
positions of `spec/t1` over its four trees (2^18, 2^18, 2^15, 2^12 leaves).

| arity | digests sent | their bytes | hashes on chain |
|---:|---:|---:|---:|
| 2, as pinned | 961 | 24,025 | 1,049 |
| 4 | 1,413 | 35,325 | 501 |
| 8 | 2,159 | 53,975 | 321 |

At arity 4 the proof is 11,300 bytes longer: the EIP-7623 floor rises by about 450,000 gas, more
than the hashes it saves (at most about 150,000 of E). Arity enters no term of the summed soundness
error; it is dropped for the transaction it costs.

## 6.6 The bytes of the call

The call on `spec/t1` is 54,276 bytes: the selector, the ABI head (64), the proof (51,626, padded
to 51,648) and the 80 public words (2,560, of which 2,287 bytes are zero). The proof: its head
3,545 (roots 50, values at z 1,224 and at gz 1,224, composition at z 192, FRI roots 50, nonces 32,
the last layer 768, the header 5); its leaves 24,656 (23 in each tree: trace 424, composition 232,
each FRI layer 208, each with a 16-byte salt); its digests 23,425 (937 of 25 bytes). Of its bytes 2,587 are zero
and 51,680 nonzero. The standard price binds: 2,256,628 on Osaka rules (section 6.7).
The floor, 21,000 + 10z + 40n, is 2,114,160; it binds only for E below 6z + 24n = 1,255,896, and
the E of the Yul verifier through the entry is 1,395,676 under Prague, 139,780 above. The Yul
verifier called without the entry pays 2,187,988 (E 1,329,724). This section gave the floor as 2,137,370 until the
correction: counted with a zero selector, 4 zero bytes more than the call carries.

| candidate | bytes | floor | whole transaction | what it touches |
|---|---:|---:|---:|---|
| 22 queries at a 24-bit query grind | -1,965, mean | -78,600 | about -67,000 | the set: 100.24 to 100.75 bits, a Lean recheck; the AVX2 prover about 4.2 s |
| FRI leaves without salts | -736 | -29,440 | about -12,200 | zero knowledge of the FRI commitments |
| gz values only for the 41 columns read at the next row | -240 | -9,600 | about -10,000 | the wire and the verifiers; no term of the sum |
| public words in 8 bytes | -1,920, all zero | -19,200 | about -6,000 | the ABI of the entry |

Not offered: one fold fewer (-3,166 bytes, E about +180,000), arity 4 (+11,300 bytes), digests
under 25 bytes (below 100 bits of collision resistance), trace or composition leaves without
salts (zero knowledge). None is taken for 0.9.4; each is a change of the wire, the ABI or the set.

## 6.7 Forged calls on a chain

`evm/redteam_chain.py` deploys the entry and the Yul verifier on a local anvil chain, sends the
proof as a transaction, then 1,000 forged transactions (bit flips, byte replacements, truncations
and swapped words), none equal to the proof; CI runs it on every push, on the pinned proof
and on a user transfer (`--spec spec/t1-user`). At the previous pin (2q + 2 rows) each proof
passed and its 1,000 forgeries all reverted. At 2q + 7 with the DEEP coefficients drawn apart at
gz, on Osaka rules, anvil 1.10.1:

| proof | the proof itself | forged transactions |
|---|---|---:|
| `spec/t1`, 51,826 bytes | accepted, transaction gas 2,387,945 | 1,000, 0 accepted |
| `spec/t1-user`, 52,501 bytes | accepted, transaction gas 2,406,173 | 1,000, 0 accepted |

At 2q + 7 with one coefficient a column shared by z and gz they were 51,626 bytes at 2,256,628
gas and 52,551 bytes at 2,282,723.

## 6.8 Levers, modeled

A study of the proof shape against the whole verify transaction, at 100 or more summed bits, one
transaction, no outer proof. It changes nothing of the 0.9.4 proof: every figure here is a model,
`python3 evm/levers.py` (64 seeds of random query positions). The bits port
`stark_params::Report` and give 100.24 at the shape of `spec/t1`; the bytes follow the wire of
section 6.6 with the multiproof digests counted on random positions (957 on average, 961 on the
positions of the previous pin); the execution starts from its anvil figure, 1,404,787, and
scales each part of `evm/gas_profile.py` by the count it grows with: hashes for the Merkle walk,
queries times opened values for DEEP, queries times folds times the radix for FRI (80%) and
queries times the last layer (20%, an assumed split), proof bytes for the copies. One point
calibrates it, so a shape far from `spec/t1` carries a larger error.

| shape | bits | proof | E | whole transaction |
|---|---:|---:|---:|---:|
| `spec/t1`: rate 2^-7, 23 queries, grinds 20, radix 8 | 100.24 | 52,132 | 1,404,787 | 2,270,851 (2,272,383 on anvil) |
| a 24-bit query grind, 22 queries | 100.75 | 50,115 | 1,362,593 | about 2,196,000 |
| rate 2^-8, 21 queries | 103.76 | 50,280 | 1,349,283 | about 2,186,000 |
| rate 2^-9, 18 queries | 100.80 | 45,784 | 1,243,256 | about 2,008,000 |
| rate 2^-9, 17 queries, a 24-bit query grind | 100.31 | 43,637 | 1,199,379 | about 1,930,000 |
| the same, the four inversions batched in one | 100.31 | 43,637 | 1,195,247 | about 1,926,000 |

The lowest at 100 summed bits is about 1,926,000 gas, 15% under `spec/t1`: rate 2^-9 (a 2^20
domain, four times the prover work and memory of the trees), 17 queries and a query grind of 24
bits (2^24 Keccak calls a proof, 16 times the grind of 20 bits). Each lever alone, against
`spec/t1`:

- **Grinding.** 24 bits on the query draw drop one query: about -74,000. The grind is a cost of
  the prover, paid on every proof, on the device that proves.
- **Rate.** A query at rate 2^-9 buys 4.49 bits, at 2^-7 3.49, so fewer queries reach 100 bits;
  the trees deepen by two levels. The largest lever: about -263,000 at 20-bit grinds.
- **FRI radix 16.** Worse: a leaf carries 16 values, the proof grows by about 6,500 bytes, about
  +291,000. A smaller last layer (2^3) adds a fold and is worse by about 217,000.
- **Path batching.** The multiproof already shares every digest two paths share. Sending the top
  levels of each tree whole (a cap of 2^4) saves hashes and adds digests: about +4,000.
- **Batched inversion.** The four MODEXP calls (4,032 gas under Osaka) as one inversion and nine
  multiplications: about -4,100, and the four live in three part contracts.
- **Trace width.** One trace column fewer: about -9,300, from its leaf bytes, its two values out
  of the domain and its DEEP term. A narrower trace is a change of the statement.

Before any of these is taken, the chosen shape needs its verifier generated and measured on a
chain, its Lean sum, and its prover time on the devices that prove.

## 6.9 FRI, STIR and WHIR against one million gas

`python3 evm/schemes.py --capacity` (a model calibrated at `spec/t1`: 100.24 bits, 2,272,032 gas
against 2,272,383 on anvil) searches rate, radix, grind and Merkle cap for each low-degree test,
at 100 summed bits up to the Johnson radius and a prover of at most 10 s on one thread. Best total:

| statement | FRI | STIR | WHIR |
|---|---:|---:|---:|
| T1: 51 columns over Goldilocks, 301 constraints | 1,938,198 | 2,025,795 | 2,033,170 |
| 16 columns, 100 constraints, a 31-bit field | 1,192,698 | 1,199,642 | 1,204,748 |
| T1 in the capacity regime, not proven | 1,303,345 | 1,310,101 | 1,317,476 |

One million is not reached. With a degree of 2^11 the test has one or two folding rounds, so STIR
and WHIR save little; the opened rows of the trace and the composition and their two paths fill
most of the proof, and the EIP-7623 floor (40 gas a nonzero byte) asks for a proof under about
23,500 bytes.

The statement itself, inside the prover of today (`python3 evm/schemes.py --statements`, FRI at
rate 2^-7, the public words packed into 8 bytes):

| change to T1 | total | against T1 | prover, one thread (model) |
|---|---:|---:|---:|
| public words packed | 2,255,966 | -13,409 | 2.35 s, as today |
| and the ranges of the public amounts checked by the contract | 2,248,033 | -21,342 | 2.35 s |
| and 13 constant columns, not 19 | 2,196,914 | -72,461 | 2.15 s |
| and 9 constant columns | 2,162,644 | -106,731 | 2.01 s |
| one Poseidon2 lane, 2^12 rows, 30 columns | 2,080,715 | -188,660 | 2.95 s, over today |

The best inside the prover of today is about 5% under T1. None changes privacy or soundness, and
each needs a new statement, its Lean sum and its verifier: not taken for 2.6% to 5%.

## 6.10 Candidates for the next proof format, none taken alone
Wire only and proven, soundness unchanged: the verifier derives the FRI leaf slot of the previous fold (24 bytes a query a
layer, 1,104 bytes, about -17,700 gas on `spec/t1`) and composition chunk 0 at z (24 bytes). Dropped: a Goldilocks^2 field
(BCHKS25 Theorems 4.2 and 4.5 set m = ceil(sqrt(rho)/eta): 25 queries at rate 2^-7, not 23). Open: leaves without salts.

## 6.11 The T2 verifier

The T2 set (140 bits, [03-soundness.md](03-soundness.md) section 3.6) on chain: the same
generators with `NONOS_SET=t2` write `evm/src/T2*.sol` and `evm/vyper/t2_entry.vy`. Each Merkle
node and leaf is two Keccak-256 calls (35-byte digests), and the transcript state is 35 bytes.
The last layer has 256 coefficients: written out in the FRI part it passes the 24,576-byte code
limit, and a loop over them cost 874,045 against 622,553 written out, so it is summed in two parts
of its own (`T2Last1`, `T2Last2`, `ci/gen_yul_last.py`), FRI returning the point and the last fold of
each query and the verifier adding the halves. Measured on a 4-vCPU Intel Xeon 2.10 GHz cloud container:

| | deployed (`875988c`) | this repository | command |
|---|---:|---:|---|
| E, the Yul verifier, every account cold | 2,189,365 | 2,189,445 | `NONOS_SET=t2 pytest -s evm/tests/test_t1_yul_verifier.py` |
| E, through `t2_entry.vy` | 2,304,030 | 2,304,110 | `NONOS_SET=t2 pytest -s evm/tests/test_t1_entry.py` |
| the transaction to the entry, local anvil (Foundry 1.10.1) | 3,466,782 | 3,466,862 | `NONOS_SET=t2 python evm/redteam_chain.py --forged 300` |
| forged transactions | 300 sent, 300 reverted, 0 accepted | 300 sent, 300 reverted, 0 accepted | same |

The deployed column is the verifier on mainnet, generated from `875988c`. This repository adds
one check, that the two nullifiers differ (NS-01 in [11-review.md](11-review.md)): 80 gas. The
same transaction measured 3,464,094 on anvil 1.5.1 and 3,466,782 on Foundry 1.10.1: the two
versions price it differently, so each figure names its version (NS-09).

No split by part is measured at T2; the three figures above nest as below.

```mermaid
flowchart TD
    TX["the transaction to the entry, local anvil<br/>3,466,782 gas"] --> EN["E through t2_entry.vy<br/>2,304,030 gas"]
    EN --> YUL["E of the Yul verifier, every account cold<br/>2,189,365 gas"]
    YUL --> PARTS["T2VerifierYul.sol and its 16 parts, 17 calls<br/>T2Deep carries the transcript"]
    PARTS --> LAST["T2Last1, T2Last2: the 256 coefficients<br/>of the last layer, summed in two halves"]
    PROOF["the 70,536-byte proof"] --> FLOOR["EIP-7623 floor near 2.8 million,<br/>before any execution"]
    FLOOR -.-> TX
```

Every call to a part asks for `not(0)` gas rather than reading `gas()`: the same gas forwarded
(EIP-150), and no GAS opcode for ERC-7562 to refuse in ERC-4337 validation
(`evm/tests/test_gas_opcode.py`).

The 70,536-byte proof sets an EIP-7623 floor near 2.8 million by itself, before any execution; a
T2 transfer cannot cost less than its bytes at 40 gas each.
