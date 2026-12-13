# NONOS Operating System (AGPL-3.0-or-later)
"""The T1 verifier's multiproofs in Yul, a measurement beside
evm/vyper/t1_merkle.vy, its counts from spec/t1 (ci/t1shape.py).

The query keys are sorted by Batcher's odd-even merge sort on 32 slots
(ci/gen_vyper_sort.py), pruned for the shape's query count: the spare slots would hold
the largest key, so a comparator whose upper slot holds it never swaps and is
dropped, and one whose lower slot holds it always swaps and becomes a
renaming of the two slots. What is left sorts exactly as the full network
does on such inputs; the slots' final names are checked to be the identity.

    python3 ci/gen_yul_merkle.py [--check]

Writes evm/src/T1Merkle.sol; with --check, exits 1 if it differs."""

import os

from gen_vyper_sort import network
from t1shape import DEPTHS, FIRST, HEAD, OFFS, Q, ROOTS, TREES, WIDTHS
import yul_merkle_wide
from vygen import ROOT, WIDE, emit
from yul_merkle import BODY, KEYS, TREE

OUT = os.path.join(ROOT, "evm", "src", "T1Merkle.sol")
M = "0x" + "FF" * 25 + "00" * 7
# Scratch past the output array (0x80, OFFS words): the sorted keys, one
# leaf's bytes, then the queue.
KEYS_AT = 0x80 + 32 * OFFS
LEAF = KEYS_AT + 32 * Q
QUEUE = LEAF + 32 * -(-max(WIDTHS) // 32)


def pruned(used):
    """The comparators left of Batcher's network on the next power of two."""
    n = 1 << (used - 1).bit_length()
    name, top, out = list(range(n)), set(range(used, n)), []
    for a, b in network(n):
        if b in top:
            continue
        if a in top:
            name[a], name[b] = name[b], name[a]
            top.discard(a)
            top.add(b)
            continue
        out.append((name[a], name[b]))
    assert name[:used] == list(range(used)), "the sorted keys stay in the first slots"
    return out


def text():
    assert Q <= 32, "a key's low five bits name its query"
    cmp = pruned(Q)
    pad = " " * 20
    sort = "\n".join(f"{pad}{{ let a := mload({KEYS_AT + 32 * i}) let b := mload({KEYS_AT + 32 * j}) "
                     f"if gt(a, b) {{ mstore({KEYS_AT + 32 * i}, b) mstore({KEYS_AT + 32 * j}, a) }} }}"
                     for i, j in cmp)
    common = dict(keys=hex(KEYS_AT), leaf=hex(LEAF), queue=hex(QUEUE), queue1=hex(QUEUE + 32), m=M, q=Q)
    tree = TREE
    if WIDE:
        # The 71 bytes of a node and the tag byte of a leaf fit the leaf scratch.
        assert max(WIDTHS) + 1 <= QUEUE - LEAF and 99 <= QUEUE - LEAF
        tree = yul_merkle_wide.TREE
        common |= dict(hi=hex(((1 << 24) - 1) << 232), idx="0xFFFFFFFF", leaf32=hex(LEAF + 32), leaf35=hex(LEAF + 35),
                       leaf67=hex(LEAF + 67), leaf70=hex(LEAF + 70))
    trees = []
    for tr in range(TREES):
        d = DEPTHS[tr]
        keys = KEYS.substitute(common, dmask=(1 << d) - 1, sort=sort) if tr == 0 or d != DEPTHS[tr - 1] else ""
        trees.append("            {\n" + tree.substitute(common, ft=FIRST + tr, qt=Q * tr, dtop=1 << d, r=ROOTS[tr],
                                                         r32=ROOTS[tr] + 32, lw1=WIDTHS[tr] + 1,
                                                         lw=WIDTHS[tr], keysblock=keys) + "            }")
    return BODY.substitute(outb=32 * OFFS, keys=hex(KEYS_AT), treesbody="\n".join(trees), leaf=hex(LEAF),
                           queue=hex(QUEUE), trees=TREES, ncmp=len(cmp), q=Q, noffs=OFFS, head=HEAD)


if __name__ == "__main__":
    emit([(OUT, text())])
