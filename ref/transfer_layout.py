# NONOS Operating System (AGPL-3.0-or-later)
"""The transfer AIR's columns, block schedule and public word offsets
(air8/src/shield/layout.rs), and its rules' expressions: tuples over the
window (cur, next), compared by structure as the engine's are."""

LOG_ROWS, BLOCK = 11, 32
LANE, W, BIT, ACC, WT = (0, 8), (16, 20), (24, 25), (26, 28), (27, 29)
NK, CMI, V, DUMMY, RBIT, RACC, COLUMNS = 30, (34, 38), 42, (47, 48), 49, 50, 51
REGISTERS = list(range(30, 47)) + [47, 48]
NK_BLOCK, PK_BLOCK, T_BLOCK, CM_BLOCK, PATH_BLOCK, DEPTH = 0, 1, 2, 3, 4, 26
NF_BLOCK = PATH_BLOCK + DEPTH
SPEND = NF_BLOCK + 3
OUT_BLOCKS = (SPEND, SPEND + 1, SPEND)
SUB_BLOCK, SUB_HEIGHT = SPEND + 1, 3
INSERT_BLOCK = SUB_BLOCK + 5
INSERT_DEPTH = DEPTH - SUB_HEIGHT
BLOCKS = INSERT_BLOCK + INSERT_DEPTH


def log_rows_for(queries):
    """The rows of a proof under `queries`: 2^LOG_ROWS, or more when the
    schedule, the last real row and the 2 queries + 2 random rows do not fit."""
    log = LOG_ROWS
    while BLOCKS * BLOCK + 2 * queries + 3 > 1 << log:
        log += 1
    return log


# The accumulators carry one subtree node across a block.
CARRY = (ACC[0], WT[0], ACC[1], WT[1])
# Each input's position bound: a 64-row range-check segment.
BOUND_SEGMENTS = (NF_BLOCK * BLOCK // 64, NF_BLOCK * BLOCK // 64 + 1)
R_OLD, R_MEM, R_NEW, N, NF, CMW = 11, 15, 19, 23, (24, 28), (32, 36, 40)
FEE, TIP, AMOUNT_IN, AMOUNT_OUT, ASSET = 44, 45, 46, 47, 48
ASSET_BITS = (56, 56, 48)
Q = (64, 68, 72, 76)
WORDS = 80
TAG = {"cm": 1, "nf": 2, "nf_dummy": 3, "nk": 4, "pk": 5, "t": 6}


def c(v): return ("c", v)
def cur(i): return ("cur", i)
def nxt(i): return ("next", i)
def add(a, b): return ("add", a, b)
def sub(a, b): return ("sub", a, b)
def mul(a, b): return ("mul", a, b)
def select(s, a, b): return add(a, mul(s, sub(b, a)))


class Rules:
    def __init__(self):
        self.rules = []  # [expr, rows]

    def at(self, row, e):
        for r in self.rules:
            if r[0] == e:
                if row not in r[1]:
                    r[1].append(row)
                return
        self.rules.append([e, [row]])

    def sets(self):
        sets, idx = [], []
        for _, rows in self.rules:
            s = sorted(rows)
            if s not in sets:
                sets.append(s)
            idx.append(sets.index(s))
        return sets, idx
