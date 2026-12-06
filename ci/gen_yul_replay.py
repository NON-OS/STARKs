# NONOS Operating System (AGPL-3.0-or-later)
"""The T1 verifier's transcript in Yul, a measurement beside
evm/vyper/t1_replay.vy, with its constants read from t1_consts.vy (written by
ci/gen_vyper_t1.py) so the two cannot drift apart.

    python3 ci/gen_yul_replay.py [--check]

Writes evm/src/T1Replay.sol; with --check, exits 1 if it differs."""

import os
import re

from vygen import ROOT, emit
from yul_replay import BODY

OUT = os.path.join(ROOT, "evm", "src", "T1Replay.sol")


def text():
    src = open(os.path.join(ROOT, "evm", "vyper", "t1_consts.vy")).read()
    c = dict(re.findall(r"^(\w+): constant\(\w+\) = (\w+)$", src, re.M))
    return BODY.substitute(prefix=c["PREFIX"], per=c["PERIODIC_DIGEST"], rows=c["ROWSETS_DIGEST"],
                           sinv=c["SHIFT_INV"])


if __name__ == "__main__":
    emit([(OUT, text())])
