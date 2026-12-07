# 28. The gas floor of the T1 verifier

Status: measured on the pinned T1 proof (`spec/t1`), the Yul verifier
(`evm/src/T1VerifierYul.sol`) on titanoboa's local EVM. `python3 evm/gas_profile.py` regenerates
every figure here.

## 1. The floor

Since EIP-7623 a transaction pays the greater of two prices for its calldata:

    21,000 + max(4z + 16n + E, 10z + 40n)

with z zero bytes, n nonzero bytes and E the execution gas. At the T1 set (docs/29: 25 queries
after a 26-bit grind, 100.72 bits) the verify call carries the 56,613-byte proof and the 66
public words: 58,820 bytes, 2,173 of them zero, 56,647 nonzero. So:

| | gas |
|---|---:|
| the floor, 21,000 + 10z + 40n | **2,308,610** |
| the standard price without execution, 21,000 + 4z + 16n | 936,044 |
| E at which the floor binds, 6z + 24n | **1,372,566** |
| E of the Yul verifier | 1,518,045 |
| the call today, Yul | 2,454,089 |

No verifier of this proof can cost less than 2,308,610 gas. The Yul verifier is 145,479 gas
above that: once E falls to 1,372,566 the floor binds, and a cheaper verifier no longer lowers the
bill. That is the target for path A, the cuts that leave the proof's bytes unchanged: 10% of E.

Below the floor, only the proof's bytes count, at 40 gas a nonzero byte. Those are the levers of
[docs/22](22-format8-on-chain.md) and the sweep of [docs/29](29-proof-bytes-sweep.md) (rate, query
count, grind, digest length), which change the proof and its soundness; the T1 set is the
sweep's choice.

## 2. Where the gas goes

Every opcode the call runs is charged to the part contract running it, its memory expansion and
Keccak words included; a call's own charge goes to the caller, its callee's work to the callee.
The opcodes account for 1,516,701 gas; the other 1,344 are spent inside four MODEXP precompile
calls (EIP-2565, 336 each), the field inversions in DEEP, the periodic columns and the divisors.
Every gas of E is attributed.

| stage | Keccak | field | calldata | memory | stack, ALU, control | calls, MODEXP | total |
|---|---:|---:|---:|---:|---:|---:|---:|
| verifier frame, 15 calls | 0 | 1,752 | 23,676 | 11,639 | 11,941 | 36,500 | 85,508 |
| transcript | 5,454 | 25 | 2,232 | 1,391 | 20,187 | 0 | 29,289 |
| multiproofs, 4 trees | 55,272 | 0 | 13,389 | 32,735 | 295,351 | 0 | 396,747 |
| DEEP | 0 | 50,215 | 25,659 | 9,138 | 218,564 | 436 | 304,012 |
| FRI | 0 | 59,800 | 5,242 | 39,298 | 273,900 | 0 | 378,240 |
| composition at z, 11 parts | 0 | 76,312 | 25,922 | 62,059 | 158,648 | 1,308 | 324,249 |
| **all** | **60,726** | **188,104** | **96,120** | **156,260** | **978,591** | **38,244** | **1,518,045** |

"Field" is `MULMOD`, `ADDMOD`, `MUL` and `MOD`; "calldata" is `CALLDATALOAD` and `CALLDATACOPY`;
"memory" is `MLOAD`, `MSTORE`, `MCOPY` and return data; "calls" is `STATICCALL`, cold at 2,600 for
each of the 14 part contracts, and warm at 100 for the second call to T1Deep, which carries the
transcript too, and for MODEXP.

## 3. What the verification needs

The work the proof asks for is small beside its overhead:

- **Hashing.** 1,324 Keccak calls cost 60,726 gas: 108 in the transcript and 1,216 in the
  multiproofs, one for each opened leaf and each node the walk computes.
- **Arithmetic.** 35,474 field opcodes cost 188,104 gas. Lazy reduction (`ci/yulexpr.py`) already
  leaves most products as plain `MUL` and reduces once.
- **The parts.** 14 cold calls and one warm cost 36,500 gas; the 24,576-byte code limit sets
  the count.

With the four MODEXP calls these are 287,074 gas, 19% of E. The other 1,230,971 is stack, ALU,
control, memory and calldata traffic around them, 388,079 opcodes in all. Per unit of work:

| stage | opcodes | per unit of work |
|---|---:|---|
| multiproofs | 104,189 | 86 per Keccak call |
| FRI | 120,142 | 11.0 per field opcode |
| DEEP | 94,332 | 10.2 per field opcode |
| composition at z | 94,109 | 6.3 per field opcode |

## 4. Path A

The cuts below were made at the set before the sweep (26 queries, a 24-bit query grind), whose
proof was 58,410 bytes; each figure is as measured there, where they took E from 1,936,120 to
1,557,105. In order of each stage's stack, ALU and control gas at that set:

1. **Multiproofs, 304,477 gas.** A queue entry was one word, a digest's 25 bytes
   over its heap index, masked apart at each read: 102 opcodes a Keccak call. As two words, the
   digest masked once as it enters the queue and the index beside it, the walk is 89 and E falls
   by 43,096 gas. A Yul function for the walk, a branch-free sibling select and an absolute
   calldata pointer were each measured and each cost more. The keys, a leaf and the queue moved
   from 0x2400, 0x2800 and 0x4000 to just past the output array: 2,562 less. What is left is
   the queue's own work, about as tight as Yul writes it: a hand count of the walk in raw EVM
   comes to much the same opcodes. The four trees, written out with each tree's depth, leaf
   width and root offset constant, take 4,098 less, and with fewer values live an absolute
   pointer for the wire's digests now pays: 966 less.
2. **FRI, 284,400 gas.** The 52 folds' inverse DFTs and the Horner in r over F_p^3, and the
   last layer at each query's point. The last layer was one term a coefficient, c_j y^j, with
   y^j advanced by a reduction each time; four coefficients a term, y^j (c_j + y c_(j+1) +
   y^2 c_(j+2) + y^3 c_(j+3)), take a quarter of the reductions and assignments, and E falls by
   53,560 gas. Eight a term run out of stack slots. The folds' inverse DFTs on the stack, a Yul
   function of eight variables a coordinate, cost 2,235 more than the memory slots, the
   assignments and the call outweighing the loads; the leaf's range checks four values a word
   (a lane is at or above p when its high half is all ones and its low half nonzero) cost 33,066
   more. Both were refused. The two folds, written out with the layer a constant in every
   offset and shift and the coset's inverse a literal, take 10,634 less, and the last layer's
   192 coordinates, checked and stored in a loop at about 107 gas each, loaded straight-line,
   13,845.
3. **DEEP, 225,784 gas.** One row sum a query against the 60 coefficients
   ([27-deep-delta.md](27-deep-delta.md)). Each trace value was its own statement, three
   assignments and a range check: 11.6 opcodes a field opcode. Summed five values a statement,
   one assignment a coordinate and one range check, E falls by 29,302 gas. Six values, or two
   composition chunks a statement, run out of stack slots. The inverses of x - z and x - gz
   recomputed y = z s and adj's y-only products y1 y2, y2^2 and y1^2 at each query; computed
   once for each point, E falls by a further 10,658. The claims' sums ran one loop over 2W + K
   indices, skipping the gz range and computing each gamma's index with a branch; three loops
   stepping a claim pointer and a gamma pointer take 7,680 less. Its scratch, packed past its
   output array, takes 1,191 less, the batch inversion's way back, written out, 5,045, and
   each query's three extension products inline in place of calls to mul3, 3,366.
4. **Composition at z, 158,900 gas, and 62,203 gas of memory.** The 11 parts are generated
   straight-line code, every temporary in a memory slot. Each temporary had its own slot, and
   each part kept its outputs at 0x1000 and its slots from 0x2000, so memory, whose cost is
   quadratic, ended at up to 29,312 bytes. The slots are now reused by liveness
   (`YulCode.compact`: an address is free once the line holding its last read is done) and
   start past the outputs at 0x80: the parts end at 608 to 9,472 bytes, and E falls by
   35,563 gas. The 2,334 temporaries read exactly once are now inlined into their one read
   before the slots are renumbered: each slot is written once and such an expression reads
   only such slots, calldata and constants, so evaluating it later gives the same value. The
   memory round trips go and the code shrinks: 28,221 less. The smaller code lets the products
   go inline where they went by a call to MUL3: all of the second divisor inverses' (8,594
   less), and the first 114 of the periodic columns' and 94 of the first inverses', the most
   the code limit allows (17,252 less). The smaller code puts the 214 row rules in four parts
   rather than five: one call and one copy of the sets' sums fewer, 7,729 less.
5. **The frame, 86,593 gas.** The first four parts take the proof as calldata, copied once to a
   68,622-byte buffer. The buffer began at 0x10000, and memory's quadratic cost was paid on its
   end, 134,158 bytes; nothing at or above 0x6000 is written until those four calls return, so it
   began there instead, and E fell by 21,605 gas. The four parts' outputs, at 0x1000 to 0x5c20,
   are now packed past Solidity's array of part addresses and the buffer starts at 0x3600:
   4,611 less. The 153 claims at z and at gz, copied in a loop, are copied straight-line:
   12,267 less. H(z)'s power z^4069 and its chunks' Horner, loops over 12 bits and 8 chunks,
   are written out: 3,950 less. Of the rest, 36,500 is the calls. T1Deep now inherits T1Replay, so one
   contract of 14,699 bytes carries both and the verifier calls it twice, the second time warm:
   2,540 less. An EIP-2930 access list naming the 14 contracts makes each first call warm for
   2,400 gas paid up front: 100 saved a contract, 1,400 in all.
6. **The transcript, 20,174 gas.** z must be off the trace domain and the evaluation coset,
   which the replay tested by 30 extension squarings. Every 2^k-th root of unity of F_p^3 lies
   in F_p (p^3 - 1 = (p - 1)(p^2 + p + 1), the second factor odd), so a z outside F_p is off
   both, and the powers are taken only for z in F_p: 6,456 less. The 66 public words, checked
   in a loop with a branch a word, are checked straight-line into one flag: 6,825 less. The 26
   query positions, squeezed in a loop that rewrote the state and tag each time, are written
   out with both set once: 2,836 less.
7. **Returned arrays.** The transcript, the multiproofs and DEEP returned their outputs (6,976,
   3,456 and 2,496 bytes) through Solidity's encoder, which copied each array word by word into
   fresh memory. A static array's ABI encoding is its words, so each part returns them straight
   from its assembly: the same bytes, 33,248 less. FRI's tables from 0x80 and the transcript's
   scratch past its output array take 637 and 678 more.

Each cut is measured by `evm/gas_profile.py` and kept only if `spec/t1` is still accepted and
every tampering test still refuses. Once E is at or below the binding point, further execution
cuts no longer lower the bill.

## 5. What path A can still reach

Thirty cuts took E from 1,936,120 to 1,557,105 (379,015 gas) at the set before the sweep; the
sweep's set then took it to 1,518,045 and the floor to 2,308,610. The folds' DFTs on the
stack and their range checks four values a word were measured and cost more. Each pass that
found gas found 1 to 3% of E, and the passes are running out: the candidate left, estimated and
not yet measured, is merging the parts that fit one contract (about 10,000), against the
145,479 (10% of E) still between E and the floor.

So path A is not expected to reach the floor. What remains is the work itself, and the stack and
memory traffic straight-line Yul needs around each field operation and each hash. Closing the
rest of the gap needs a proof with fewer bytes, which lowers the floor and changes the
soundness figures ([docs/22](22-format8-on-chain.md)), or a verifier written below Yul.

## 6. Reproduce

    python3 evm/gas_profile.py --json profile.json
    cd evm/tests && python -m pytest -q -s test_t1_yul_verifier.py
