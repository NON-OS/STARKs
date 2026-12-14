# NONOS Operating System (AGPL-3.0-or-later)
"""The T1 verifier's constants, from the reference (ref/): the transcript's
state after its label, the set's identity and the AIR's shape; the periodic
columns' and row sets' digests it absorbs after the statement; and where
each part of the head sits in a compact proof of spec/t1's shape.

    python3 ci/gen_vyper_t1.py [--check]

Writes evm/vyper/t1_consts.vy; with --check, exits 1 if it differs."""

import os
import sys

from t1shape import DIG, LOG_N, N
from vygen import ROOT, SET, WIDE, emit

sys.path.insert(0, os.path.join(ROOT, "ref"))
from field import GENERATOR, inv  # noqa: E402
from keccak import keccak256  # noqa: E402
from shape import row_constraints, row_sets  # noqa: E402
from transcript import Transcript, be64  # noqa: E402
from transcript_wide import WideTranscript  # noqa: E402
from transfer_air import TransferAir  # noqa: E402

OUT = os.path.join(ROOT, "evm", "vyper", "t1_consts.vy")
KEYS = ("log_blowup", "queries", "query_grind", "commit_grind", "deep_grind", "final_log", "log_arity")
# The set, as spec/t1/shape.txt records it.
SPEC = os.path.join(ROOT, "spec", SET, "shape.txt")
PARAMS = {k: int(v) for k, v in (ln.split() for ln in open(SPEC)) if k in KEYS}


def shape_margin():
    """The random-row margin of the set, which its identity names."""
    return int(dict(ln.split() for ln in open(SPEC))["zk_margin"])


def shape():
    """The counts the encoding depends on; the values of the set itself are PARAMS."""
    return {k: int(v) for k, v in (ln.split() for ln in open(SPEC)) if k not in PARAMS or k in ("queries", "log_arity")}


def text():
    s = shape()
    # Any statement shapes the constants; its nullifiers must differ.
    air = TransferAir([int(i == 28) for i in range(s["words"])])
    t = WideTranscript(b"NONOS-STARK8") if WIDE else Transcript(b"NONOS-STARK8")
    margin = shape_margin()  # named when it is not 2, the margin of format 8, or DEEP pairs
    pairs = int(dict(ln.split() for ln in open(SPEC)).get("pair_gammas", 0))
    t.absorb(b"".join(PARAMS[k].to_bytes(4, "big") for k in KEYS) + (margin.to_bytes(4, "big") if margin != 2 or pairs else b"")
             + ((1).to_bytes(4, "big") if pairs else b""))
    t.absorb(b"".join(be64(v) for v in (air.width, air.log_rows, air.max_degree, air.constraints)))
    per = keccak256(b"".join(be64(len(c)) + b"".join(be64(v) for v in c) for c in air.periodic()))
    sets, rc = row_sets(air), row_constraints(air)
    rows = keccak256(be64(len(sets)) + b"".join(be64(len(x)) + b"".join(be64(r) for r in x) for x in sets)
                     + be64(len(rc)) + b"".join(be64(k) for k in rc))
    w, k, f, last = s["width"], s["chunks"], s["folds"], s["last"]
    at, offs = 5, {}
    for name, n in (("ROOTS", 2 * DIG), ("TRACE_Z", 24 * w), ("TRACE_GZ", 24 * w), ("COMP_Z", 24 * k),
                    ("DEEP_NONCE", 8), ("FRI_ROOTS", f * DIG), ("COMMIT_NONCES", 8 * f),
                    ("LAST", 24 * last), ("QUERY_NONCE", 8), ("OPENINGS", 0)):
        offs[name], at = at, at + n
    lines = [
        "# pragma version 0.4.3",
        "# SPDX-License-Identifier: AGPL-3.0-or-later",
        "# NONOS Operating System",
        '"""',
        "@title The T1 transfer verifier's constants (generated)",
        "@notice Written by ci/gen_vyper_t1.py from the reference: the transcript",
        "        after its label, identity and shape; the digests it absorbs after",
        "        the statement; the shape of spec/t1 and its head's offsets.",
        '"""',
        "",
        f"PREFIX: constant(bytes32) = 0x{t.state[:32].hex()}",
        f"PERIODIC_DIGEST: constant(bytes32) = 0x{per.hex()}",
        f"ROWSETS_DIGEST: constant(bytes32) = 0x{rows.hex()}",
        f"SHIFT_INV: constant(uint256) = {inv(GENERATOR)}",
        f"DIG: constant(uint256) = {DIG}",
    ]
    lines += [f"{key.upper()}: constant(uint256) = {v}" for key, v in s.items()]
    if WIDE:
        # The last three bytes of the state, at the top of a word.
        lines.append(f"PREFIX3: constant(uint256) = {int.from_bytes(t.state[32:], 'big') << 232}")
    lines += [f"{key}_GRIND: constant(uint256) = {PARAMS[key.lower() + '_grind']}" for key in ("QUERY", "COMMIT", "DEEP")]
    # gamma a column, gamma'' a chunk, delta, then gamma' a column when the set pairs them.
    lines += [f"GAMMAS: constant(uint256) = {w + k + 1 + (w if pairs else 0)}"]
    # The composition's divisors (z^n - 1, z - 1, then each row set's) are
    # inverted in two halves, three coordinates each.
    half = (s["sets"] + 2) // 2
    lines += [f"INV1: constant(uint256) = {3 * half}", f"INV2: constant(uint256) = {3 * (s['sets'] + 2 - half)}"]
    # A composition chunk's stride, n - (Q + 1) (stark8::stark::domain).
    lines += [f"LOG_N: constant(uint256) = {LOG_N}", f"STRIDE: constant(uint256) = {N - (PARAMS['queries'] + 1)}"]
    lines += [f"AT_{name}: constant(uint256) = {v}" for name, v in offs.items()]
    return "\n".join(lines) + "\n"


if __name__ == "__main__":
    emit([(OUT, text())])
