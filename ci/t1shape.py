# NONOS Operating System (AGPL-3.0-or-later)
"""Every count the T1 verifier's generators depend on, from spec/t1/shape.txt:
the head's offsets, the trees, their leaves' widths, the regions each part
is handed, and the layout of the offsets array t1_merkle returns (each
query's leaf per tree, then each tree's first leaf)."""

import os

from vygen import ROOT, SET, WIDE

_S = {k: int(v) for k, v in (ln.split() for ln in open(os.path.join(ROOT, "spec", SET, "shape.txt")))}
W, K, Q, LOG_L, FOLDS, LAST = (_S[k] for k in ("width", "chunks", "queries", "log_l", "folds", "last"))
# The trace: 2^LOG_N rows, the evaluation domain 2^log_blowup times larger.
LOG_N = LOG_L - _S["log_blowup"]
N = 1 << LOG_N
# Random rows at the end of the trace: 2 queries + the margin.
ZK = 2 * Q + _S["zk_margin"]
# The statement: its public words, the AIR's row sets and row rules.
WORDS, SETS, RULES = _S["words"], _S["sets"], _S["rules"]
# The four amounts below 2^61 (fee, tip, the public amounts in and out) and
# the transfer asset's three limbs, below 2^56, 2^56 and 2^48.
FEE_AT, ASSET_AT = _S["fee_at"], _S["asset_at"]
# The two nullifiers, four words each (air8 shield layout NF).
NF_AT = 24
ASSET_BITS = (56, 56, 48)
DIG = 35 if WIDE else 25
TREES = 2 + FOLDS
# The head: magic and version, then each part in order.
AT = {}
_at = 5
for _name, _n in (("ROOTS", 2 * DIG), ("TRACE_Z", 24 * W), ("TRACE_GZ", 24 * W), ("COMP_Z", 24 * K),
                  ("DEEP_NONCE", 8), ("FRI_ROOTS", FOLDS * DIG), ("COMMIT_NONCES", 8 * FOLDS),
                  ("LAST", 24 * LAST), ("QUERY_NONCE", 8), ("OPENINGS", 0)):
    AT[_name], _at = _at, _at + _n
HEAD = AT["OPENINGS"]
# Each tree's depth, leaf width in bytes and root's offset in the head.
DEPTHS = [LOG_L, LOG_L] + [LOG_L - 3 * (l + 1) for l in range(FOLDS)]
WIDTHS = [16 + 8 * W, 16 + 24 * K + 24] + [16 + 24 * 8] * FOLDS
ROOTS = [AT["ROOTS"], AT["ROOTS"] + DIG] + [AT["FRI_ROOTS"] + DIG * l for l in range(FOLDS)]
# The offsets array: Q per tree, then each tree's first leaf.
OFFS = Q * TREES + TREES
FIRST = Q * TREES
# A region handed to a part: every leaf of its tree, and 8 bytes more, as a
# 32-byte read of a leaf's last values runs that far past it.
REGION = [Q * w + 8 for w in WIDTHS]
LAST_BYTES = 24 * LAST + 8
# DEEP's coefficients: gamma a column, gamma'' a chunk, delta, then gamma' a
# column when the set pairs them (T1 and T2).
PAIRS = _S.get("pair_gammas", 0)
GAMMAS = W + K + 1 + (W if PAIRS else 0)
# A last layer longer than this is evaluated in two parts of its own
# (ci/gen_yul_last.py): 256 coefficients written out pass the 24,576-byte
# code limit in one contract, and a loop over them costs a third more.
SPLIT = LAST > 64
