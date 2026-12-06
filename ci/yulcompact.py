# NONOS Operating System (AGPL-3.0-or-later)
"""Memory slots of generated straight-line Yul, compacted: once-read
temporaries inlined into their read, the rest renumbered by liveness."""

import heapq
import re


def _stored(line):
    """(slot, expression) if the line is one statement `mstore(slot, e)`."""
    s = line.strip()
    m = re.match(r"mstore\((\d+), ", s)
    if not m:
        return None
    depth = 0
    for i in range(len("mstore"), len(s)):
        depth += (s[i] == "(") - (s[i] == ")")
        if depth == 0:
            return (int(m.group(1)), s[m.end():i]) if i == len(s) - 1 else None
    return None


def inline_once(lines, lo, hi):
    """Each slot in [lo, hi) written by a line of its own and read once, on a
    later line, has its expression moved into that read. Every slot is
    written once and its expression reads only such slots, calldata and
    constants, so evaluating it later gives the same value; the memory
    round trip goes."""
    ref = re.compile(r"mload\((\d+)\)")
    reads, home = {}, {}
    for n, ln in enumerate(lines):
        for a in ref.findall(ln):
            reads[int(a)] = reads.get(int(a), 0) + 1
        st = _stored(ln)
        if st and lo <= st[0] < hi:
            home[st[0]] = n
    pure = lambda e: all(lo <= int(a) < hi for a in ref.findall(e))  # noqa: E731
    expr, gone = {}, set()
    for n, ln in enumerate(lines):
        ln = ref.sub(lambda m: f"{expr[int(m.group(1))]}" if int(m.group(1)) in expr else m.group(0), ln)
        lines[n] = ln
        st = _stored(ln)
        if st and lo <= st[0] < hi and reads.get(st[0]) == 1 and home.get(st[0]) == n and pure(st[1]):
            expr[st[0]] = st[1]
            gone.add(n)
    return [ln for n, ln in enumerate(lines) if n not in gone]


def compact(text, lo, hi, to=None):
    """text with the slots in [lo, hi) renumbered by liveness: a slot's
    address is reused once the line holding its last read is done, never
    within one line, so a statement's reads all precede its writes. The
    code is straight-line; memory, whose cost is quadratic, ends at the
    most slots live at once rather than at every temporary ever made. The
    slots move to `to` when given."""
    slot = re.compile(r"(mload|mstore)\((\d+)")
    lines = inline_once(text.split("\n"), lo, hi)
    last = {}
    for n, ln in enumerate(lines):
        for op, a in slot.findall(ln):
            if lo <= int(a) < hi:
                last[int(a)] = n
    new, free, top = {}, [], lo if to is None else to
    for n, ln in enumerate(lines):
        for op, a in slot.findall(ln):
            a = int(a)
            if lo <= a < hi and a not in new:
                assert op == "mstore", f"slot {a} read before it is written"
                if free:
                    new[a] = heapq.heappop(free)
                else:
                    new[a], top = top, top + 32
        lines[n] = slot.sub(lambda m: f"{m.group(1)}({new.get(int(m.group(2)), int(m.group(2)))}"
                            if lo <= int(m.group(2)) < hi else m.group(0), ln)
        for a, end in last.items():
            if end == n:
                heapq.heappush(free, new[a])
    return "\n".join(lines)
