# NONOS Operating System (AGPL-3.0-or-later)
"""The T1 verifier's transcript in Yul, a measurement beside
evm/vyper/t1_replay.vy, with its constants read from t1_consts.vy (written by
ci/gen_vyper_t1.py) so the two cannot drift apart.

    python3 ci/gen_yul_replay.py [--check]

Writes evm/src/T1Replay.sol; with --check, exits 1 if it differs."""

import os
import re

from vygen import ROOT, SET, WIDE, emit
from t1shape import ASSET_AT, ASSET_BITS, AT, FEE_AT, NF_AT, FOLDS, GAMMAS, HEAD, K, LAST, LOG_L, LOG_N, Q, W, WORDS
import yul_replay
import yul_replay_wide

OUT = os.path.join(ROOT, "evm", "src", "T1Replay.sol")


# The statement's label, absorbed before its words.
LABEL = b"NONOS-TRANSFER-8-V4"
# Where the data of an absorb starts: after the 32-byte state and the tag, or
# after the 35-byte state of the T2 set (its tag follows the data).
DATA = 0x3023 if WIDE else 0x3021
# Where the scratch starts: past the output array, which the gammas at gz
# make longer.
SCRATCH = 0x3000
BODY = yul_replay_wide.BODY if WIDE else yul_replay.BODY
HI = ((1 << 24) - 1) << 232


def words():
    """The statement's words, straight-line: each below p, the four amounts
    below 2^61, the limbs of the asset below their widths, the two nullifiers
    apart (one note spent twice is refused here, as TransferAir::new refuses
    it), each written as 8 bytes in order after the label."""
    pad, out = " " * 12, [" " * 12 + "let bad := 0"]
    width = {FEE_AT + j: 61 for j in range(4)} | {ASSET_AT + j: b for j, b in enumerate(ASSET_BITS)}
    for i in range(WORDS):
        cap = f" bad := or(bad, shr({width[i]}, w))" if i in width else ""
        out.append(f"{pad}{{ let w := calldataload({36 + 32 * i}) bad := or(bad, gt(w, 0xFFFFFFFF00000000)){cap} "
                   f"mstore({DATA + len(LABEL) + 8 * i}, shl(192, w)) }}")
    eqs = [f"eq(calldataload({36 + 32 * (NF_AT + j)}), calldataload({36 + 32 * (NF_AT + 4 + j)}))" for j in range(4)]
    out.append(f"{pad}bad := or(bad, and(and({eqs[0]}, {eqs[1]}), and({eqs[2]}, {eqs[3]})))")
    out.append(pad + "if bad { revert(0, 0) }")
    return "\n".join(out)


def text():
    assert 0x80 + 32 * (6 + 3 * GAMMAS + 3 * FOLDS + Q) <= SCRATCH, "the scratch starts past the output array"
    src = open(os.path.join(ROOT, "evm", "vyper", f"{SET}_consts.vy")).read()
    c = dict(re.findall(r"^(\w+): constant\(\w+\) = (\w+)$", src, re.M))
    at = lambda k: 32 * (6 + 3 * GAMMAS + 3 * FOLDS + k)  # noqa: E731
    if WIDE:
        qpos = "\n".join(f"            mstore(0x3120, or(s3, {hex(k << 168 | 2 << 160)})) mstore(add(out, {at(k)}), "
                          f"and(shr(192, keccak256(0x3100, 44)), {(1 << LOG_L) - 1}))" for k in range(Q))
    else:
        qpos = "\n".join(f"            mstore(0x3121, {hex(k << 192)}) mstore(add(out, {at(k)}), "
                          f"and(shr(192, keccak256(0x3100, 41)), {(1 << LOG_L) - 1}))" for k in range(Q))
    wide = dict(prefix3=c["PREFIX3"], hi=hex(HI), tag2=hex(2 << 160), tag3=hex(3 << 160)) if WIDE else {}
    return BODY.substitute(**wide, logn=LOG_N, logl=LOG_L, nwords=WORDS, label=LABEL.ljust(32, b"\0").hex(), slen=len(LABEL) + 8 * WORDS, qpos=qpos, outb=32 * (6 + 3 * GAMMAS + 3 * FOLDS + Q), words=words(), prefix=c["PREFIX"], per=c["PERIODIC_DIGEST"], rows=c["ROWSETS_DIGEST"],
                           sinv=c["SHIFT_INV"], nout=6 + 3 * GAMMAS + 3 * FOLDS + Q, head1=HEAD + 1,
                           at_tz=AT["TRACE_Z"], at_tgz=AT["TRACE_GZ"], at_cz=AT["COMP_Z"], tw=24 * W, cw=24 * K,
                           at_dn=AT["DEEP_NONCE"], at_fr=AT["FRI_ROOTS"], at_cn=AT["COMMIT_NONCES"],
                           at_last=AT["LAST"], lw=24 * LAST, at_qn=AT["QUERY_NONCE"], gammas=GAMMAS, gbytes=96 * GAMMAS, folds=FOLDS,
                           q=Q, at_betas=32 * (6 + 3 * GAMMAS), at_pos=32 * (6 + 3 * GAMMAS + 3 * FOLDS),
                           lmask=(1 << LOG_L) - 1, deep_grind=c["DEEP_GRIND"], commit_grind=c["COMMIT_GRIND"],
                           query_grind=c["QUERY_GRIND"])


if __name__ == "__main__":
    emit([(OUT, text())])
