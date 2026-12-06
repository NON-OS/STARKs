# pragma version 0.4.3
# SPDX-License-Identifier: AGPL-3.0-or-later
# NONOS Operating System
"""
@title The T1 transfer verifier's constants (generated)
@notice Written by ci/gen_vyper_t1.py from the reference: the transcript
        after its label, identity and shape; the digests it absorbs after
        the statement; the shape of spec/t1 and its head's offsets.
"""

PREFIX: constant(bytes32) = 0x3ed66e6064613548180950daa9acb007ca2aa303d4bdce4d18b2203b370ae611
PERIODIC_DIGEST: constant(bytes32) = 0xa79c920ecced3373c6505326ad64388ac6849ebb20717de96778ea72348760f2
ROWSETS_DIGEST: constant(bytes32) = 0x3bf9775768b05c8b7cf9b7b0f38c9b6ffc049b8e43a01906022296d414161975
SHIFT_INV: constant(uint256) = 2635249152773512046
DIG: constant(uint256) = 25
WIDTH: constant(uint256) = 51
CHUNKS: constant(uint256) = 8
QUERIES: constant(uint256) = 26
LOG_L: constant(uint256) = 18
FOLDS: constant(uint256) = 3
LAST: constant(uint256) = 8
LOG_ARITY: constant(uint256) = 1
QUERY_GRIND: constant(uint256) = 24
COMMIT_GRIND: constant(uint256) = 20
DEEP_GRIND: constant(uint256) = 20
GAMMAS: constant(uint256) = 110
AT_ROOTS: constant(uint256) = 5
AT_TRACE_Z: constant(uint256) = 55
AT_TRACE_GZ: constant(uint256) = 1279
AT_COMP_Z: constant(uint256) = 2503
AT_DEEP_NONCE: constant(uint256) = 2695
AT_FRI_ROOTS: constant(uint256) = 2703
AT_COMMIT_NONCES: constant(uint256) = 2778
AT_LAST: constant(uint256) = 2802
AT_QUERY_NONCE: constant(uint256) = 2994
AT_OPENINGS: constant(uint256) = 3002
