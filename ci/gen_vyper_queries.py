# NONOS Operating System (AGPL-3.0-or-later)
"""The T1 verifier's per-query checks in Vyper (ref/stark.py, ref/fri.py): every
claim and opened value canonical; DEEP tying each query's trace and
composition rows to the claims at z and gz; FRI's three radix-8 folds, each
checked against the next layer's leaf, down to the last layer.

    python3 ci/gen_vyper_queries.py [--check]

Writes evm/vyper/t1_rows.vy (each query's row sums), t1_deep.vy (the
claims, and each query's DEEP value) and t1_fri.vy (the folds and the last
layer), three contracts for the size limit; with --check, exits 1 if any
differs."""

import os

import vyq_deep
import vyq_fold
import vyq_fri
import vyq_last
import vyq_rows
from vyq import CONSTS, DEEP_NOTE, FRI_NOTE, LAST_NOTE, PRE, ROWS_NOTE
from vygen import ROOT, emit

OUT = [os.path.join(ROOT, "evm", "vyper", f) for f in ("t1_rows.vy", "t1_deep.vy", "t1_fri.vy", "t1_last.vy")]


def text():
    vyq_fold.check()
    r = (PRE.format(title="The T1 transfer verifier's row sums", notice=ROWS_NOTE) + CONSTS
         + vyq_rows.ROWS_HEAD + "\n".join(vyq_rows.body()) + "\n")
    d = (PRE.format(title="The T1 transfer verifier's DEEP values", notice=DEEP_NOTE) + CONSTS
         + vyq_deep.DEEP_HEAD + vyq_deep.TAIL)
    f = (PRE.format(title="The T1 transfer verifier's FRI folds", notice=FRI_NOTE) + CONSTS
         + vyq_fri.FRI_HEAD + vyq_fri.body() + "\n" + vyq_fri.END)
    la = PRE.format(title="The T1 transfer verifier's last layer", notice=LAST_NOTE) + CONSTS + vyq_last.BODY
    return r, d, f, la


if __name__ == "__main__":
    emit(list(zip(OUT, text())))
