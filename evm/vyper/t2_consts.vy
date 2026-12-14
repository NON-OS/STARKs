# pragma version 0.4.3
# SPDX-License-Identifier: AGPL-3.0-or-later
# NONOS Operating System
"""
@title The T2 transfer verifier's constants (generated)
@notice Written by ci/gen_vyper_t1.py from the reference: the transcript
        after its label, identity and shape; the digests it absorbs after
        the statement; the shape of spec/t2 and its head's offsets.
"""

PREFIX: constant(bytes32) = 0x4e52a2b312a26ae40737865003403bd2551ac882e12421d13b5563c09bbfa18b
PERIODIC_DIGEST: constant(bytes32) = 0xa79c920ecced3373c6505326ad64388ac6849ebb20717de96778ea72348760f2
ROWSETS_DIGEST: constant(bytes32) = 0xa7403648aea3b1523b86168083903957e65d21f8c5895e0bb05e117d1a5a8c8a
SHIFT_INV: constant(uint256) = 2635249152773512046
DIG: constant(uint256) = 35
WIDTH: constant(uint256) = 51
CHUNKS: constant(uint256) = 8
QUERIES: constant(uint256) = 27
LOG_L: constant(uint256) = 20
FOLDS: constant(uint256) = 1
LAST: constant(uint256) = 256
LOG_ARITY: constant(uint256) = 1
ZK_MARGIN: constant(uint256) = 7
WORDS: constant(uint256) = 80
SETS: constant(uint256) = 37
RULES: constant(uint256) = 251
FEE_AT: constant(uint256) = 44
ASSET_AT: constant(uint256) = 48
DEPTH: constant(uint256) = 26
PAIR_GAMMAS: constant(uint256) = 1
PREFIX3: constant(uint256) = 59525181138578969922118104321366858953609719252374185254915240359411717242880
QUERY_GRIND: constant(uint256) = 24
COMMIT_GRIND: constant(uint256) = 24
DEEP_GRIND: constant(uint256) = 24
GAMMAS: constant(uint256) = 111
INV1: constant(uint256) = 57
INV2: constant(uint256) = 60
LOG_N: constant(uint256) = 11
STRIDE: constant(uint256) = 2020
AT_ROOTS: constant(uint256) = 5
AT_TRACE_Z: constant(uint256) = 75
AT_TRACE_GZ: constant(uint256) = 1299
AT_COMP_Z: constant(uint256) = 2523
AT_DEEP_NONCE: constant(uint256) = 2715
AT_FRI_ROOTS: constant(uint256) = 2723
AT_COMMIT_NONCES: constant(uint256) = 2758
AT_LAST: constant(uint256) = 2766
AT_QUERY_NONCE: constant(uint256) = 8910
AT_OPENINGS: constant(uint256) = 8918
