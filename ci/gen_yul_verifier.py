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
from yul_verifier import BODY

sys.path.insert(0, os.path.join(ROOT, "ref"))
from keccak import keccak256  # noqa: E402

OUT = os.path.join(ROOT, "evm", "src", "T1VerifierYul.sol")
SIGS = {
    "replay": "replay(bytes,uint256[66])",
    "check": "check(bytes,uint256[26])",
    "deep": "deep(bytes,uint256[135],uint256[26],uint256[3],uint256[330])",
    "fri": "fri(bytes,uint256[135],uint256[26],uint256[78],uint256[9])",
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
    return BODY.substitute(imm=imm, init=init, load=load, n=N, **{f"s_{k}": v for k, v in sel.items()})


if __name__ == "__main__":
    emit([(OUT, text())])
