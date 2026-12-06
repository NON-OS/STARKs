# NONOS Operating System (AGPL-3.0-or-later)
"""The T1 transfer verifier in Yul, end to end, a measurement beside
evm/vyper/t1_verifier.vy: the sixteen Yul parts called in the same order on
the same values. The proof is copied once, into a call buffer whose bytes
argument sits after the largest static head, so each proof-reading call
rewrites only its selector and head.

    python3 ci/gen_yul_verifier.py [--check]

Writes evm/src/T1VerifierYul.sol; with --check, exits 1 if it differs."""

import os
import sys

from vygen import ROOT, emit
from t1shape import FOLDS, GAMMAS, OFFS, Q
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
N = 16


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
    lay = dict(ptr=ptr, len=ptr + 4, data=ptr + 36, nout=32 * (6 + 3 * GAMMAS + 3 * FOLDS + Q),
               posm=hex(0x1000 + 32 * (6 + 3 * GAMMAS + 3 * FOLDS)), betm=hex(0x1000 + 32 * (6 + 3 * GAMMAS)), qb=32 * Q, offb=32 * OFFS, hpos=hpos, hz=hz,
               hgam=hz + 96, gamb=96 * GAMMAS, esb=96 * Q, hbet=hz + 96 * Q, betb=96 * FOLDS)
    return BODY.substitute(imm=imm, init=init, load=load, n=N, **lay, **{f"s_{k}": v for k, v in sel.items()})


if __name__ == "__main__":
    emit([(OUT, text())])
