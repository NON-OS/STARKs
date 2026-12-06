# NONOS Operating System (AGPL-3.0-or-later)
"""The T1 per-query contracts' shape, constants and common head, for
ci/gen_vyper_queries.py."""

import os
import sys

from vygen import P, ROOT

sys.path.insert(0, os.path.join(ROOT, "ref"))
from field import GENERATOR as SHIFT, inv, root_of_unity  # noqa: E402

from t1shape import FIRST, FOLDS, GAMMAS, HEAD, K, LAST, LAST_BYTES, LOG_L, OFFS, Q, REGION, W  # noqa: E402,F401
W18 = root_of_unity(LOG_L)
TBL = [pow(W18, d << (6 * t), P) for t in range(3) for d in range(64)]
SINV = [inv(pow(SHIFT, 8 ** l, P)) for l in range(FOLDS)]
# The last layer's coset shift, SHIFT^(8^FOLDS).
S3 = pow(SHIFT, 8 ** FOLDS, P)
PRE = '''# pragma version 0.4.3
# SPDX-License-Identifier: AGPL-3.0-or-later
# NONOS Operating System
"""
@title {title} (generated)
@notice Written by ci/gen_vyper_queries.py. {notice} Offsets are
        t1_merkle.vy's, whose roots bind the rows.
"""
'''
ROWS_NOTE = """Per query, its trace row's
        sums against the gammas of z and of gz, plus its composition chunks'
        against theirs, and its last column R; every value below p."""
DEEP_NOTE = """Every claim at z and gz and
        chunk, and every opened trace and composition value, below p; per
        query, DEEP's value a / (x - z) + b / (x - gz) + R, from its rows and
        the claims, for FRI's layer 0; and the claims at z and gz, checked."""
FRI_NOTE = """Every FRI value below p; per query,
        its DEEP value equals layer 0's value and each radix-8 fold the next
        layer's; the last fold is returned for t1_last.vy."""
LAST_NOTE = """Every last-layer coefficient below p,
        and each query's last fold equal to the last layer at its point."""
CONSTS = f'''
import f3
import t1_consts as C

P: constant(uint256) = {P}
M: constant(uint256) = {2**64 - 1}
SHIFT: constant(uint256) = {SHIFT}
G12: constant(uint256) = {root_of_unity(12)}
S3: constant(uint256) = {S3}
# w18^(d 64^t), t = 0, 1, 2 and d < 64: w18^e from e's three base-64 digits.
TBL: constant(uint256[192]) = {TBL}
SINV: constant(uint256[{FOLDS}]) = {SINV}
ONE: constant(uint256) = 1
N18: constant(uint256) = 262144


'''
