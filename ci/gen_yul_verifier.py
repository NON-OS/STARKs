# NONOS Operating System (AGPL-3.0-or-later)
"""The T1 transfer verifier in Yul, end to end, a measurement beside
evm/vyper/t1_verifier.vy: the Yul parts (fifteen, the row rules in four) called in the same order on
the same values. The proof is copied once, into a call buffer whose bytes
argument sits after the largest static head, so each proof-reading call
rewrites only its selector and head.

    python3 ci/gen_yul_verifier.py [--check]

Writes evm/src/T1VerifierYul.sol; with --check, exits 1 if it differs."""

import os
import sys

from vygen import ROOT, emit
from t1shape import AT, FOLDS, GAMMAS, OFFS, Q, SETS, SPLIT, WORDS
from gen_vyper_divisors import N as N_ROWS
from gen_yul_rules import PARTS as RULES
from yul_verifier import BODY

sys.path.insert(0, os.path.join(ROOT, "ref"))
from keccak import keccak256  # noqa: E402

OUT = os.path.join(ROOT, "evm", "src", "T1VerifierYul.sol")
# The composition's divisors, inverted in two halves of three coordinates.
INV1 = 3 * ((SETS + 2) // 2)
INV2 = 3 * (SETS + 2) - INV1
SIGS = {
    "replay": f"replay(bytes,uint256[{WORDS}])",
    "check": f"check(bytes,uint256[{Q}])",
    "deep": f"deep(bytes,uint256[{OFFS}],uint256[{Q}],uint256[3],uint256[{3 * GAMMAS}])",
    "fri": f"fri(bytes,uint256[{OFFS}],uint256[{Q}],uint256[{3 * Q}],uint256[{3 * FOLDS}])",
    "periodic": "periodic(uint256[3])",
    "lane": "lane(uint256[153],uint256[153],uint256[42])",
    "transitions": "transitions(uint256[24],uint256[24],uint256[42],uint256[153],uint256[153],uint256[3])",
    "part": f"part(uint256[153],uint256[153],uint256[{WORDS}],uint256[3],uint256[3],uint256[{3 * SETS}])",
    "inverses": "inverses(uint256[3])",
    "rest": f"rest(uint256[3],uint256[153],uint256[3],uint256[{3 * SETS}],uint256[3],uint256[{INV1}],uint256[{INV2}])",
    "last": f"last(bytes,uint256[{Q}])",
}
# The parts: transcript, multiproofs, DEEP, FRI, periodic, two lanes,
# transitions, the row rules' parts, two inverses and the rest; a split last
# layer in two halves after them.
N = 11 + RULES + 2 * SPLIT


def text():
    sel = {k: "0x" + keccak256(v.encode())[:4].hex() for k, v in SIGS.items()}
    imm = "\n".join(f"    address private immutable P{i};" for i in range(N))
    init = "\n".join(f"        P{i} = parts[{i}];" for i in range(N))
    load = "\n".join(f"        at[{i}] = P{i};" for i in range(N))
    # The call buffer: selector, the bytes pointer, then DEEP's static head,
    # the largest (offs, pos, z, gammas); the proof's length and bytes after.
    hpos = 36 + 32 * OFFS
    hz = hpos + 32 * Q
    ptr = hz + 96 + 96 * GAMMAS - 4
    # The first four parts' outputs, packed past the array of part addresses
    # (0x80, N words), and the proof's buffer after them.
    nout = 32 * (6 + 3 * GAMMAS + 3 * FOLDS + Q)
    r0 = 0x80 + 32 * N
    r1 = r0 + nout
    r2 = r1 + 32 * OFFS
    r3 = r2 + 96 * Q
    # A split last layer: 4 words a query from FRI, then 3 from each half.
    end = r3 + (128 * Q + 2 * 96 * Q if SPLIT else 32)
    big = -(-end // 256) * 256
    # After FRI only alpha and z (the first 192 bytes at r0) are read again;
    # the claims at 0x6000 may then cover the rest of the outputs and the buffer.
    assert big >= end and r0 + 192 <= 0x6000, "the buffer starts past the outputs it is built from"
    lay = dict(ptr=ptr, len=ptr + 4, data=ptr + 36, nout=nout, r0=hex(r0), rz=hex(r0 + 96), rz1=hex(r0 + 128),
               rz2=hex(r0 + 160), rg=hex(r0 + 192), r1=hex(r1), r2=hex(r2), r3=hex(r3), big=hex(big),
               posm=hex(r0 + 32 * (6 + 3 * GAMMAS + 3 * FOLDS)), betm=hex(r0 + 32 * (6 + 3 * GAMMAS)), qb=32 * Q, offb=32 * OFFS, hpos=hpos, hz=hz,
               hgam=hz + 96, gamb=96 * GAMMAS, esb=96 * Q, hbet=hz + 96 * Q, betb=96 * FOLDS)
    # The claims at z and gz, straight-line: 153 of each, 8 bytes apart.
    claims = "\n".join(f"                mstore({0x6000 + 32 * i}, shr(192, calldataload(add(po, {AT["TRACE_Z"] + 8 * i})))) "
                       f"mstore({0x7400 + 32 * i}, shr(192, calldataload(add(po, {AT["TRACE_GZ"] + 8 * i}))))" for i in range(153))
    # z^stride by its bits, high first, then Horner over the 8 chunks from the
    # last, straight-line; a chunk's stride is n - (Q + 1) (stark8::stark::domain).
    stride = N_ROWS - (Q + 1)
    hz = ["            let w0 := z0 let w1 := z1 let w2 := z2"]
    for bit in bin(stride)[3:]:
        hz.append("            w0, w1, w2 := mul3(w0, w1, w2, w0, w1, w2)")
        if bit == "1":
            hz.append("            w0, w1, w2 := mul3(w0, w1, w2, z0, z1, z2)")
    hz.append("            let c0 := 0 let c1 := 0 let c2 := 0")
    for j in range(8, 0, -1):
        at_ = AT["COMP_Z"] + 24 * (j - 1)
        if j < 8:
            hz.append("            c0, c1, c2 := mul3(c0, c1, c2, w0, w1, w2)")
        hz.append(f"            c0 := addmod(c0, shr(192, calldataload(add(proof.offset, {at_}))), 0xFFFFFFFF00000001) "
                  f"c1 := addmod(c1, shr(192, calldataload(add(proof.offset, {at_ + 8}))), 0xFFFFFFFF00000001) "
                  f"c2 := addmod(c2, shr(192, calldataload(add(proof.offset, {at_ + 16}))), 0xFFFFFFFF00000001)")
    lay.update(hzcode="\n".join(hz))
    lay.update(rules=RULES, ainv1=32 * (8 + RULES), ainv2=32 * (9 + RULES), arest=32 * (10 + RULES))
    # The composition's buffers. A rules part's call: tz, tgz, the words,
    # alpha, the power, the sets' sums; it returns the sums and the power to
    # 0x9500. The two inverse halves after them, then the rest's output.
    wb, sb = 32 * WORDS, 96 * SETS
    lay.update(wb=wb, sb=sb, pa=9796 + wb, pp=9892 + wb, ps=9988 + wb, pisz=9988 + wb + sb,
               pout=sb + 96, ppw=hex(0x9500 + sb), inv1=hex(0xa600), i1b=32 * INV1,
               inv2=hex(0xa600 + 32 * INV1), i2b=32 * INV2, ib=32 * (INV1 + INV2),
               rpw=5092 + sb, rinv=5188 + sb, risz=5188 + sb + 32 * (INV1 + INV2), rout=hex(0xa600 + 32 * (INV1 + INV2) + 32),
               rout1=hex(0xa600 + 32 * (INV1 + INV2) + 64), rout2=hex(0xa600 + 32 * (INV1 + INV2) + 96))
    assert 0x9500 + sb + 96 <= 0xa600 and 0xa600 + 32 * (INV1 + INV2) + 128 <= 0xc000
    src = BODY.substitute(claims=claims, imm=imm, init=init, load=load, n=N, nwords=WORDS, **lay, **{f"s_{k}": v for k, v in sel.items()})
    if not SPLIT:
        return src
    # ERC-7562 (OP-012) lets validation read GAS only as the argument of the
    # call right after it; at T2 the compiler schedules stack moves between
    # the two. Asking for all gas, not(0), forwards the same (all but 1/64,
    # EIP-150) with no GAS opcode at all. T1 keeps its pinned bytes.
    src = src.replace("staticcall(gas(), a, i, isz, o, osz)", "staticcall(not(0), a, i, isz, o, osz)")
    return last(src, r3, sel["last"], ptr)


def last(src, r3, sel, ptr):
    """FRI returns the point y and the last fold of each query (ci/gen_yul_fri.py);
    the two halves of the last layer are summed at y, and the sum must be
    the fold, coordinate by coordinate."""
    r4, r5, px = r3 + 128 * Q, r3 + 224 * Q, "0xFFFFFFFF00000001"
    old = (f"            part(mload(add(at, 96)), big, isz, {hex(r3)}, 32)\n"
           f"            if iszero(eq(mload({hex(r3)}), 1)) {{ revert(0, 0) }}\n")
    assert old in src
    eq = " ".join(f"ok := and(ok, eq(addmod(mload(add(a, {32 * d})), mload(add(b, {32 * d})), {px}), mload(add(f, {32 + 32 * d}))))"
                  for d in range(3))
    new = "\n".join([
        f"            part(mload(add(at, 96)), big, isz, {hex(r3)}, {128 * Q})",
        "            // The last layer, in two halves at the point y of each query.",
        f"            mstore(big, shl(224, {sel})) mstore(add(big, 4), {ptr})",
        f"            for {{ let k := 0 }} lt(k, {Q}) {{ k := add(k, 1) }} {{ mstore(add(big, add(36, shl(5, k))), mload(add({hex(r3)}, shl(7, k)))) }}",
        f"            part(mload(add(at, {32 * (N - 2)})), big, isz, {hex(r4)}, {96 * Q})",
        f"            part(mload(add(at, {32 * (N - 1)})), big, isz, {hex(r5)}, {96 * Q})",
        "            {",
        "                let ok := 1",
        f"                for {{ let k := 0 }} lt(k, {Q}) {{ k := add(k, 1) }} {{",
        f"                    let f := add({hex(r3)}, shl(7, k)) let a := add({hex(r4)}, mul(96, k)) let b := add({hex(r5)}, mul(96, k))",
        "                    " + eq,
        "                }",
        "                if iszero(ok) { revert(0, 0) }",
        "            }", ""])
    return src.replace(old, new)


if __name__ == "__main__":
    emit([(OUT, text())])
