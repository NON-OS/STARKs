#!/usr/bin/env python3
# NONOS Operating System (AGPL-3.0-or-later)
"""Every Lemma U theorem and every T1, T2 and format 8 soundness theorem
the audit file prints rests on propext and
Quot.sound at most: no Classical.choice, no sorryAx, no added axiom.

    lake env lean Shield/Audit.lean | python3 ci/check_axioms.py
"""

import re
import sys

ALLOWED = {"propext", "Quot.sound"}
LINE = re.compile(r"'(Shield\.(?:LemmaU|T1|T2|Format8)\.[^']+)' (does not depend on any axioms|depends on axioms: \[([^\]]*)\])")


def main() -> int:
    seen, bad = 0, []
    for line in sys.stdin:
        m = LINE.search(line)
        if not m:
            continue
        seen += 1
        used = {a.strip() for a in (m.group(3) or "").split(",") if a.strip()}
        if used - ALLOWED:
            bad.append(f"{m.group(1)}: {sorted(used - ALLOWED)}")
    if seen == 0:
        print("check_axioms: no Lemma U, T1, T2 or format 8 theorem printed", file=sys.stderr)
        return 1
    for b in bad:
        print(f"check_axioms: {b}", file=sys.stderr)
    print(f"check_axioms: {seen} Lemma U, T1, T2 and format 8 theorems, {len(bad)} over propext and Quot.sound")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
