# NONOS Operating System (AGPL-3.0-or-later)
"""A sorting network in Vyper: Batcher's odd-even merge sort on 32 slots, as
compare-exchanges on scalar locals, for the T1 verifier's query keys (the
slots past the query count hold the largest key, so they sort last).

    python3 ci/gen_vyper_sort.py [--check]

Writes evm/vyper/t1_sort.vy; with --check, exits 1 if it differs."""

import os

from t1shape import Q
from vygen import ROOT, emit

OUT = os.path.join(ROOT, "evm", "vyper", "t1_sort.vy")
# The query keys, on the next power of two of slots.
USED = Q
N = 1 << (USED - 1).bit_length()


def network(n):
    """Batcher's odd-even merge sort's comparators on n = 2^k slots."""
    out, p = [], 1
    while p < n:
        k = p
        while k >= 1:
            for j in range(k % p, n - k, 2 * k):
                for i in range(min(k, n - j - k)):
                    if (i + j) // (2 * p) == (i + j + k) // (2 * p):
                        out.append((i + j, i + j + k))
            k //= 2
        p *= 2
    return out


def sorts(cmp):
    """Every 0/1 input sorts (the zero-one principle), so every input does."""
    for m in range(1 << N if N <= 16 else 0):
        v = [(m >> i) & 1 for i in range(N)]
        for a, b in cmp:
            if v[a] > v[b]:
                v[a], v[b] = v[b], v[a]
        if v != sorted(v):
            return False
    return True


def text():
    cmp = network(N)
    assert sorts(network(16)), "the construction sorts"
    lines = [
        "# pragma version 0.4.3",
        "# SPDX-License-Identifier: AGPL-3.0-or-later",
        "# NONOS Operating System",
        '"""',
        f"@title The {USED} query keys sorted ascending (generated)",
        "@notice Written by ci/gen_vyper_sort.py: Batcher's odd-even merge sort on",
        f"        {N} slots, {len(cmp)} compare-exchanges on scalar locals, the spare {N - USED}",
        "        slots holding the largest key.",
        '"""',
        "",
        "",
        "@internal",
        "@pure",
        f"def sort_keys(v: uint256[{USED}]) -> uint256[{USED}]:",
    ]
    lines += [f"    s{i}: uint256 = v[{i}]" for i in range(USED)]
    lines += [f"    s{i}: uint256 = max_value(uint256)" for i in range(USED, N)]
    lines.append("    t: uint256 = 0")
    for a, b in cmp:
        if a < USED or b < USED:
            lines += [f"    if s{a} > s{b}:", f"        t = s{a}", f"        s{a} = s{b}", f"        s{b} = t"]
    lines.append(f"    return [{', '.join(f's{i}' for i in range(USED))}]")
    return "\n".join(lines) + "\n"


if __name__ == "__main__":
    emit([(OUT, text())])
