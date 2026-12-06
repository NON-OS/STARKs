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
from t1shape import FOLDS, GAMMAS, OFFS, Q
from gen_vyper_divisors import N as N_ROWS
from gen_yul_rules import PARTS as RULES
from yul_verifier import BODY

sys.path.insert(0, os.path.join(ROOT, "ref"))
from keccak import keccak256  # noqa: E402

OUT = os.path.join(ROOT, "evm", "src", "T1VerifierYul.sol")
SIGS = {
    "replay": "replay(bytes,uint256[66])",
    "check": f"check(bytes,uint256[{Q}])",
    "deep": f"deep(bytes,uint256[{OFFS}],uint256[{Q}],uint256[3],uint256[{3 * GAMMAS}])",
    "fri": f"fri(bytes,uint256[{OFFS}],uint256[{Q}],uint256[{3 * Q}],uint256[{3 * FOLDS}])",
    "periodic": "periodic(uint256[3])",
    "lane": "lane(uint256[153],uint256[153],uint256[42])",
    "transitions": "transitions(uint256[24],uint256[24],uint256[42],uint256[153],uint256[153],uint256[3])",
    "part": "part(uint256[153],uint256[153],uint256[66],uint256[3],uint256[3],uint256[126])",
    "inverses": "inverses(uint256[3])",
    "rest": "rest(uint256[3],uint256[153],uint256[3],uint256[126],uint256[3],uint256[66],uint256[66])",
}
# The parts: transcript, multiproofs, DEEP, FRI, periodic, two lanes,
# transitions, the row rules' parts, two inverses and the rest.
N = 11 + RULES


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
    big = -(-(r3 + 32) // 256) * 256
    assert big >= r3 + 32, "the buffer starts past the outputs it is built from"
    lay = dict(ptr=ptr, len=ptr + 4, data=ptr + 36, nout=nout, r0=hex(r0), rz=hex(r0 + 96), rz1=hex(r0 + 128),
               rz2=hex(r0 + 160), rg=hex(r0 + 192), r1=hex(r1), r2=hex(r2), r3=hex(r3), big=hex(big),
               posm=hex(r0 + 32 * (6 + 3 * GAMMAS + 3 * FOLDS)), betm=hex(r0 + 32 * (6 + 3 * GAMMAS)), qb=32 * Q, offb=32 * OFFS, hpos=hpos, hz=hz,
               hgam=hz + 96, gamb=96 * GAMMAS, esb=96 * Q, hbet=hz + 96 * Q, betb=96 * FOLDS)
    # The claims at z and gz, straight-line: 153 of each, 8 bytes apart.
    claims = "\n".join(f"                mstore({0x6000 + 32 * i}, shr(192, calldataload(add(po, {55 + 8 * i})))) "
                       f"mstore({0x7400 + 32 * i}, shr(192, calldataload(add(po, {1279 + 8 * i}))))" for i in range(153))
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
        at_ = 2503 + 24 * (j - 1)
        if j < 8:
            hz.append("            c0, c1, c2 := mul3(c0, c1, c2, w0, w1, w2)")
        hz.append(f"            c0 := addmod(c0, shr(192, calldataload(add(proof.offset, {at_}))), 0xFFFFFFFF00000001) "
                  f"c1 := addmod(c1, shr(192, calldataload(add(proof.offset, {at_ + 8}))), 0xFFFFFFFF00000001) "
                  f"c2 := addmod(c2, shr(192, calldataload(add(proof.offset, {at_ + 16}))), 0xFFFFFFFF00000001)")
    lay.update(hzcode="\n".join(hz))
    lay.update(rules=RULES, ainv1=32 * (8 + RULES), ainv2=32 * (9 + RULES), arest=32 * (10 + RULES))
    return BODY.substitute(claims=claims, imm=imm, init=init, load=load, n=N, **lay, **{f"s_{k}": v for k, v in sel.items()})


if __name__ == "__main__":
    emit([(OUT, text())])
