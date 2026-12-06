# 28. The gas floor of the T1 verifier

Status: measured on the pinned T1 proof (`spec/t1`), the Yul verifier
(`evm/src/T1VerifierYul.sol`) on titanoboa's local EVM. `python3 evm/gas_profile.py` regenerates
every figure here.

## 1. The floor

Since EIP-7623 a transaction pays the greater of two prices for its calldata:

    21,000 + max(4z + 16n + E, 10z + 40n)

with z zero bytes, n nonzero bytes and E the execution gas. The verify call carries the 58,410-byte
proof and the 66 public words: 60,612 bytes, 2,185 of them zero, 58,427 nonzero. So:

| | gas |
|---|---:|
| the floor, 21,000 + 10z + 40n | **2,379,930** |
| the standard price without execution, 21,000 + 4z + 16n | 964,572 |
| E at which the floor binds, 6z + 24n | **1,415,358** |
| E of the Yul verifier | 1,863,722 |
| the call today, Yul | 2,828,294 |

No verifier of this proof can cost less than 2,379,930 gas. The Yul verifier is 448,364 gas
above that: once E falls to 1,415,358 the floor binds, and a cheaper verifier no longer lowers the
bill. That is the target for path A, the cuts that leave the proof's bytes unchanged: 24% of E.

Below the floor, only the proof's bytes count, at 40 gas a nonzero byte. Those are the levers of
[docs/22](22-format8-on-chain.md) (rate, query count, digest length), which change the proof and
its soundness; this note does not use them.

## 2. Where the gas goes

Every opcode the call runs is charged to the part contract running it, its memory expansion and
Keccak words included; a call's own charge goes to the caller, its callee's work to the callee.
The opcodes account for 1,862,378 gas; the other 1,344 are spent inside four MODEXP precompile
calls (EIP-2565, 336 each), the field inversions in DEEP, the periodic columns and the divisors.
Every gas of E is attributed.

| stage | Keccak | field | calldata | memory | stack, ALU, control | calls, MODEXP | total |
|---|---:|---:|---:|---:|---:|---:|---:|
| verifier frame, 16 calls | 0 | 1,972 | 36,240 | 26,882 | 28,069 | 41,600 | 134,763 |
| transcript | 5,496 | 1,399 | 2,258 | 3,568 | 51,435 | 0 | 64,156 |
| multiproofs, 4 trees | 56,994 | 520 | 13,959 | 37,040 | 317,026 | 0 | 425,539 |
| DEEP | 0 | 56,317 | 27,055 | 9,780 | 255,312 | 436 | 348,900 |
| FRI | 0 | 72,514 | 5,428 | 41,384 | 352,117 | 0 | 471,443 |
| composition at z, 12 parts | 0 | 77,052 | 27,362 | 103,806 | 209,393 | 1,308 | 418,921 |
| **all** | **62,490** | **209,774** | **112,302** | **222,460** | **1,213,352** | **43,344** | **1,863,722** |

"Field" is `MULMOD`, `ADDMOD`, `MUL` and `MOD`; "calldata" is `CALLDATALOAD` and `CALLDATACOPY`;
"memory" is `MLOAD`, `MSTORE`, `MCOPY` and return data; "calls" is `STATICCALL`, cold at 2,600 for
each of the 16 parts and warm at 100 for MODEXP.

## 3. What the verification needs

The work the proof asks for is small beside its overhead:

- **Hashing.** 1,362 Keccak calls cost 62,490 gas: 109 in the transcript and 1,253 in the
  multiproofs, one for each opened leaf and each node the walk computes.
- **Arithmetic.** 38,803 field opcodes cost 209,774 gas. Lazy reduction (`ci/yulexpr.py`) already
  leaves most products as plain `MUL` and reduces once.
- **The parts.** 16 cold calls cost 41,600 gas; the 24,576-byte code limit sets the count.

With the four MODEXP calls these are 315,608 gas, 17% of E. The other 1,548,114 is stack, ALU,
control, memory and calldata traffic around them, 468,933 opcodes in all. Per unit of work:

| stage | opcodes | per unit of work |
|---|---:|---|
| multiproofs | 111,680 | 89 per Keccak call |
| FRI | 149,346 | 11.7 per field opcode |
| DEEP | 107,052 | 10.5 per field opcode |
| composition at z | 114,199 | 7.6 per field opcode |

## 4. Path A

The floor is reached by removing 448,364 gas of that overhead, with the proof, the transcript
and the soundness unchanged. In order of each stage's stack, ALU and control gas:

1. **Multiproofs, 317,026 gas.** A queue entry was one word, a digest's 25 bytes
   over its heap index, masked apart at each read: 102 opcodes a Keccak call. As two words, the
   digest masked once as it enters the queue and the index beside it, the walk is 89 and E falls
   by 43,096 gas. A Yul function for the walk, a branch-free sibling select and an absolute
   calldata pointer were each measured and each cost more. Candidate: the levels of trees of one
   depth walked as unrolled code, since every heap index of a level is fixed once the keys are
   sorted.
2. **FRI, 352,117 gas.** The 52 folds' inverse DFTs and the Horner in r over F_p^3, at 11.7
   opcodes a field opcode. Candidate: fewer copies of each extension product's operands, which
   the stack column measures.
3. **DEEP, 255,312 gas.** One row sum a query against the 60 coefficients
   ([27-deep-delta.md](27-deep-delta.md)). Each trace value was its own statement, three
   assignments and a range check: 11.6 opcodes a field opcode. Summed five values a statement,
   one assignment a coordinate and one range check, it is 10.5, and E falls by 29,302 gas. Six
   values, or two composition chunks a statement, run out of stack slots.
4. **Composition at z, 209,393 gas, and 103,806 gas of memory.** The 12 parts take the claims
   and pass their results through memory. Candidate: fewer, larger parts, which cut the memory
   traffic and the cold calls together, as far as the code limit allows.
5. **The frame, 134,763 gas.** 36,240 gas copies the proof's regions from calldata to build the
   parts' calls, 26,882 is memory traffic, and 41,600 the 16 cold calls. An EIP-2930 access list
   naming the parts makes each call warm for 2,400 gas paid up front: 100 saved a part, 1,600 in
   all.

Each cut is measured by `evm/gas_profile.py` and kept only if `spec/t1` is still accepted and
every tampering test still refuses. Once E is at or below 1,415,358, further execution cuts no
longer lower the bill.

## 5. Reproduce

    python3 evm/gas_profile.py --json profile.json
    cd evm/tests && python -m pytest -q -s test_t1_yul_verifier.py
