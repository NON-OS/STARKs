# NONOS Operating System (AGPL-3.0-or-later)
"""The generated rule program (vyper/transfer_rules.vy) run by a small
interpreter in Python equals the reference's rules (ref/transfer_inst.py)
value for value on random windows and words, each rule over the same row
set; the periodic terms are the reference's columns in barycentric form."""
import os
import random
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "..", "ref"))
from field import P, add3, mul3, root_of_unity, sub3  # noqa: E402
from transfer_air import ev, periodic  # noqa: E402
from transfer_inst import instantiate  # noqa: E402
from transfer_rules import token  # noqa: E402
from t1shape import ASSET_AT, LOG_N, WORDS  # noqa: E402


def constants():
    src = open(os.path.join(ROOT, "vyper", "transfer_rules.vy")).read()
    out = {}
    for name in ("PROG", "CONSTS", "SET_START", "SET_POINTS", "PER_SLOTS", "PER_TERMS"):
        body = re.search(name + r": constant\(uint256\[\d+\]\) = \[(.*?)\]", src, re.S).group(1)
        out[name] = [int(x, 0) for x in body.replace("\n", "").split(",") if x.strip()]
    for name in ("CONSTS", "SET_POINTS"):
        out[name] = [(w >> (64 * i)) & (2**64 - 1) for w in out[name] for i in range(4)]
    return out


def run(k, cur, nxt, words):
    ops = [(w >> (16 * i)) & 0xFFFF for w in k["PROG"] for i in range(16)]
    stack, out, i = [], [], token(words)
    for op in ops:
        code, x = op >> 12, op & 0xFFF
        if code == 0: stack.append(cur[x])
        elif code == 1: stack.append(nxt[x])
        elif code == 2: stack.append((k["CONSTS"][x], 0, 0))
        elif code == 3: stack.append((words[x], 0, 0))
        elif code == 4: stack.append((i, 0, 0))
        elif code in (5, 6, 7):
            b, a = stack.pop(), stack.pop()
            stack.append((add3, sub3, mul3)[code - 5](a, b))
        elif code == 8: out.append((stack.pop(), x))
    return out


def test_the_program_is_the_rules():
    k, rng = constants(), random.Random(5)
    for asset in ([7, 8, 9], [0] * 3):
        words = [rng.randrange(1 << 61) for _ in range(WORDS)]
        words[ASSET_AT:ASSET_AT + 3] = asset
        exprs, sets, which = instantiate(words)
        cur = [tuple(rng.randrange(P) for _ in range(3)) for _ in range(51)]
        nxt = [tuple(rng.randrange(P) for _ in range(3)) for _ in range(51)]
        got = run(k, cur, nxt, words)
        assert [s for _, s in got] == which
        assert [v for v, _ in got] == [ev(e, cur, nxt) for e in exprs]
        g = root_of_unity(LOG_N)
        for s, st in enumerate(sets):
            pts = k["SET_POINTS"][k["SET_START"][s]:k["SET_START"][s + 1]]
            assert pts == [pow(g, r, P) for r in st]


def test_the_periodic_terms_are_the_columns():
    """At random y, (y^m - 1) sum c_i / (y - w_m^i) over a column's terms
    equals its values' interpolant; slot points are the w_m^i."""
    k, cols, rng = constants(), periodic(), random.Random(6)
    slots = k["PER_SLOTS"]
    terms = [(w >> (80 * i)) & (2**80 - 1) for w in k["PER_TERMS"] for i in range(3)]
    terms = [(t & (2**64 - 1), (t >> 64) & 255, t >> 72) for t in terms if t]
    for c, col in enumerate(cols):
        m = len(col)
        w = root_of_unity(m.bit_length() - 1)
        y = rng.randrange(P)
        mine = [(cv, slots[s]) for cv, s, cc in terms if cc == c]
        assert all((s >> 64) == (m == 64) for _, s in mine)
        got = sum(cv * pow(y - (s & (2**64 - 1)), P - 2, P) for cv, s in mine) * (pow(y, m, P) - 1) % P
        want = 0
        for i, v in enumerate(col):
            li = 1
            for j in range(m):
                if j != i:
                    li = li * (y - pow(w, j, P)) * pow(pow(w, i, P) - pow(w, j, P), P - 2, P) % P
            want = (want + v * li) % P
        assert got == want
