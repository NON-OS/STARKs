# NONOS Operating System (AGPL-3.0-or-later)
"""The pinned T1 proof's shape for the tests, from vyper/t1_consts.vy (which
ci/gen_vyper_t1.py writes from spec/t1): the head's length, the trees, where
each tree's first leaf sits in t1_merkle's offsets, and each region's size."""
import os
import re

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SET = os.environ.get("NONOS_SET", "t1")
SPEC = os.path.join(ROOT, "..", "spec", SET)
_C = {k: int(v) for k, v in re.findall(r"^(\w+): constant\(uint256\) = (\d+)$",
                                        open(os.path.join(ROOT, "vyper", f"{SET}_consts.vy")).read(), re.M)}
HEAD, Q, FOLDS, LAST = _C["AT_OPENINGS"], _C["QUERIES"], _C["FOLDS"], _C["LAST"]
# The statement: its words, the row sets, the asset's first limb.
WORDS, SETS, ASSET_AT = _C["WORDS"], _C["SETS"], _C["ASSET_AT"]
AT_LAST = _C["AT_LAST"]
# The trace: 2^LOG_N rows.
LOG_N = _C["LOG_N"]
# Random rows at the end of the trace: 2 queries + the margin.
ZK = 2 * Q + _C["ZK_MARGIN"]
TREES = 2 + FOLDS
FIRST = Q * TREES
TRACE_R = Q * (16 + 8 * _C["WIDTH"]) + 8
COMP_R = Q * (40 + 24 * _C["CHUNKS"]) + 8
FRI_R = Q * 208 + 8
LAST_R = 24 * LAST + 8


def regions(proof, offs):
    """The regions the parts are handed: trace, composition, FRI layers, last."""
    trace = proof[offs[FIRST]:offs[FIRST] + TRACE_R]
    comp = proof[offs[FIRST + 1]:offs[FIRST + 1] + COMP_R]
    layers = b"".join(proof[offs[FIRST + 2 + l]:offs[FIRST + 2 + l] + FRI_R] for l in range(FOLDS))
    return trace, comp, layers, proof[AT_LAST:AT_LAST + LAST_R]
