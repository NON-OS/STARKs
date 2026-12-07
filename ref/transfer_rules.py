# NONOS Operating System (AGPL-3.0-or-later)
"""The transfer AIR's layout and row rules (air8/src/shield, docs/02),
stated again: each rule an expression over the window (cur, next) that must vanish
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
def token(words):
    """1 if the transfer asset is a token, 0 for ETH; an 81st word, when
    present, is the flag."""
    return words[WORDS] if len(words) > WORDS else int(any(words[ASSET:ASSET + 3]))


def limbs(words, transfer):
    return [c(words[ASSET + i] if transfer else 0) for i in range(3)]


def cm_input(t, v, words, transfer):
    """compress(t || v, a0, a1, a2 + CM 2^48): the top limb under the tag."""
    a0, a1, a2 = limbs(words, transfer)
    return t + [v, a0, a1, add(a2, c(TAG["cm"] << ASSET_BITS[2]))]


def spend(r, lane, words):
    start(r, lane, NK_BLOCK, c(TAG["nk"]), 4, [wit(lane, i) for i in range(4)])
    output_is(r, lane, NK_BLOCK, reg4(NK))
    start(r, lane, PK_BLOCK, c(TAG["pk"]), 4, [out(lane, i) for i in range(4)])
    put(r, lane, T_BLOCK, [out(lane, i) for i in range(4)] + [wit(lane, i) for i in range(3)]
        + [c(TAG["t"])])
    put(r, lane, CM_BLOCK, cm_input([out(lane, i) for i in range(4)], cur(V + lane), words, lane == 0))
    output_is(r, lane, CM_BLOCK, reg4(CMI[lane]))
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
    put(r, lane, blk, cm_input([wit(lane, i) for i in range(4)], cur(V + 2 + j), words, j < 2))
    output_is(r, lane, blk, digest(words, CMW[j]))


def insert(r, words):
    """The 8-leaf subtree, from beside output 1, one node at a time carried a
    block in CARRY (air8/src/shield/insert.rs), then the 23-level walks."""
    s = SUB_BLOCK
    carry = [cur(col) for col in CARRY]

    def set_carry(blk, lane):
        for i, col in enumerate(CARRY):
            r.at(load(blk), sub(nxt(col), out(lane, i)))

    put(r, 1, s, digest(words, Q[0]) + digest(words, Q[1]))
    put(r, 0, s + 1, digest(words, Q[2]) + digest(words, Q[3]))
    put(r, 1, s + 1, digest(words, CMW[0]) + digest(words, CMW[1]))
    set_carry(s + 1, 1)
    put(r, 0, s + 2, carry + [out(0, i) for i in range(4)])
    put(r, 1, s + 2, digest(words, CMW[2]) + [c(0)] * 4)
    set_carry(s + 2, 1)
    put(r, 1, s + 3, carry + [out(1, i) for i in range(4)])
    set_carry(s + 3, 0)
    put(r, 1, s + 4, carry + [out(1, i) for i in range(4)])
    empty = zeros(SUB_HEIGHT)[SUB_HEIGHT]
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
    i = c(token(words))
    r.at(0, add(a, mul(sub(c(1), i), b)))
    r.at(0, mul(i, b))


def bounds(r, words):
    """Each input's position below 8n + 4: the range check proves 8n + 3 -
    pos below 2^61; lane 1's accumulator held two more load rows."""
    limit = add(mul(c(8), c(words[N])), c(3))
    for lane, seg in enumerate(BOUND_SEGMENTS):
        real = sub(c(1), cur(DUMMY[lane]))
        r.at(64 * seg + 63, sub(cur(RACC), mul(real, sub(limit, cur(ACC[lane])))))
    for blk in (NF_BLOCK + 2, NF_BLOCK + 3):
        r.at(load(blk), sub(nxt(ACC[1]), cur(ACC[1])))


def rules(words):
    r = Rules()
    for lane in (0, 1):
        spend(r, lane, words)
    for (lane, j) in ((0, 0), (0, 1), (1, 2)):
        commit(r, lane, OUT_BLOCKS[j], j, words)
    insert(r, words)
    values(r, words)
    bounds(r, words)
    return r
