# NONOS Operating System (AGPL-3.0-or-later)
"""The transfer AIR's layout and row rules (air8/src/shield, docs/24), stated
again: each rule an expression over the window (cur, next) that must vanish
on its rows, gathered in order of first appearance, as the engine gathers
them, so the transcript and the powers of alpha agree."""

from poseidon2 import zeros
from transfer_layout import *  # noqa: F401,F403


def load(blk): return 0 if blk == 0 else BLOCK * blk - 1
def inp(lane, blk, i): return (cur if blk == 0 else nxt)(LANE[lane] + i)
def out(lane, i): return cur(LANE[lane] + i)
def wit(lane, i): return cur(W[lane] + i)


def put(r, lane, blk, lanes):
    for i, e in enumerate(lanes):
        r.at(load(blk), sub(inp(lane, blk, i), e))


def start(r, lane, blk, tag, n, chunk): put(r, lane, blk, chunk + [c(0), c(0), tag, c(n)])
def absorb(r, lane, blk, chunk): put(r, lane, blk, chunk + [out(lane, 4 + i) for i in range(4)])


def level(r, lane, blk, node, wl):
    b, s = cur(BIT[wl]), [wit(wl, i) for i in range(4)]
    put(r, lane, blk, [select(b, node[i], s[i]) for i in range(4)]
        + [select(b, s[i], node[i]) for i in range(4)])


def accumulate(r, blk, al, first):
    acc, wt, b = ACC[al], WT[al], cur(BIT[al])
    if first:
        r.at(load(blk), sub(nxt(acc), b))
        r.at(load(blk), sub(nxt(wt), c(2)))
    else:
        r.at(load(blk), sub(nxt(acc), add(cur(acc), mul(b, cur(wt)))))
        r.at(load(blk), sub(nxt(wt), add(cur(wt), cur(wt))))


def output_is(r, lane, blk, want, scale=None):
    for i, w in enumerate(want):
        d = sub(cur(LANE[lane] + i), w)
        r.at(BLOCK * blk + BLOCK - 1, d if scale is None else mul(scale, d))


def digest(words, at): return [c(words[at + i]) for i in range(4)]
def reg4(col): return [cur(col + i) for i in range(4)]
def asset_id(words, transfer):
    """The transfer asset's id; a 67th word, when present, is the id."""
    i = words[66] if len(words) > 66 else int(any(words[ASSET:ASSET + 5]))
    return i if transfer else 0


def spend(r, lane, words):
    start(r, lane, NK_BLOCK, c(TAG["nk"]), 4, [wit(lane, i) for i in range(4)])
    output_is(r, lane, NK_BLOCK, reg4(NK))
    start(r, lane, PK_BLOCK, c(TAG["pk"]), 4, [out(lane, i) for i in range(4)])
    start(r, lane, CM_BLOCK, c(TAG["cm"]), 10, [out(lane, i) for i in range(4)])
    c1 = CM_BLOCK + 1
    absorb(r, lane, c1, [cur(V + lane), c(asset_id(words, lane == 0)), wit(lane, 0), wit(lane, 1)])
    absorb(r, lane, c1 + 1, [wit(lane, 0), wit(lane, 1), c(0), c(0)])
    output_is(r, lane, c1 + 1, reg4(CMI[lane]))
    for l in range(DEPTH):
        level(r, lane, PATH_BLOCK + l, [out(lane, i) for i in range(4)], lane)
        accumulate(r, PATH_BLOCK + l, lane, l == 0)
    d = cur(DUMMY[lane])
    output_is(r, lane, PATH_BLOCK + DEPTH - 1, digest(words, R_MEM), sub(c(1), d))
    real = lambda e: mul(sub(c(1), d), e)
    start(r, lane, NF_BLOCK, select(d, c(TAG["nf"]), c(TAG["nf_dummy"])), 9,
          [select(d, cur(NK + i), wit(lane, i)) for i in range(4)])
    absorb(r, lane, NF_BLOCK + 1, [real(cur(CMI[lane] + i)) for i in range(4)])
    for blk in (NF_BLOCK, NF_BLOCK + 1):
        r.at(load(blk), sub(nxt(ACC[lane]), cur(ACC[lane])))
    absorb(r, lane, NF_BLOCK + 2, [real(cur(ACC[lane])), c(0), c(0), c(0)])
    output_is(r, lane, NF_BLOCK + 2, digest(words, NF[lane]))


def commit(r, lane, blk, j, words):
    start(r, lane, blk, c(TAG["cm"]), 10, [wit(lane, i) for i in range(4)])
    absorb(r, lane, blk + 1, [cur(V + 2 + j), c(asset_id(words, j < 2)), wit(lane, 0), wit(lane, 1)])
    absorb(r, lane, blk + 2, [wit(lane, 0), wit(lane, 1), c(0), c(0)])
    output_is(r, lane, blk + 2, digest(words, CMW[j]))


def insert(r, words):
    put(r, 0, SUB_BLOCK, digest(words, CMW[0]) + digest(words, CMW[1]))
    put(r, 1, SUB_BLOCK, digest(words, CMW[2]) + [c(0)] * 4)
    put(r, 1, TOP_BLOCK, [out(0, i) for i in range(4)] + [out(1, i) for i in range(4)])
    empty = zeros(2)[2]
    for l in range(INSERT_DEPTH):
        blk = INSERT_BLOCK + l
        old = [c(x) for x in empty] if l == 0 else [out(0, i) for i in range(4)]
        level(r, 0, blk, old, 0)
        level(r, 1, blk, [out(1, i) for i in range(4)], 0)
        accumulate(r, blk, 0, l == 0)
    last = INSERT_BLOCK + INSERT_DEPTH - 1
    output_is(r, 0, last, digest(words, R_OLD))
    output_is(r, 1, last, digest(words, R_NEW))
    r.at(BLOCK * last + BLOCK - 1, sub(cur(ACC[0]), c(words[N])))


def values(r, words):
    for j in range(5):
        r.at(64 * j + 63, sub(cur(RACC), cur(V + j)))
    v, w = (lambda j: cur(V + j)), (lambda i: c(words[i]))
    a = sub(sub(sub(add(v(0), w(AMOUNT_IN)), v(2)), v(3)), w(AMOUNT_OUT))
    b = sub(sub(sub(v(1), v(4)), w(FEE)), w(TIP))
    i = c(asset_id(words, True))
    r.at(0, add(a, mul(sub(c(1), i), b)))
    r.at(0, mul(i, b))


def rules(words):
    r = Rules()
    for lane in (0, 1):
        spend(r, lane, words)
    for (lane, j) in ((0, 0), (0, 1), (1, 2)):
        commit(r, lane, OUT_BLOCKS[j], j, words)
    insert(r, words)
    values(r, words)
    return r

