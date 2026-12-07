# NONOS Operating System (AGPL-3.0-or-later)
"""The transfer's rules for given words (air8::shield::instantiate):
gathered on stand-ins, so two equal words never merge two rules and the
shape, the row sets and the transcript are one for every statement; then
each stand-in replaced by its word, and the token flag's by the flag."""

from transfer_layout import WORDS
from transfer_rules import rules, token


def stand_in(i): return (1 << 60) + ((i + 1) << 36) + 0x5A5A


FLAG_STAND_IN = (1 << 60) + 0x01234567


def subst(e, f):
    if e[0] == "c":
        return ("c", f(e[1]))
    if e[0] in ("cur", "next"):
        return e
    return (e[0], subst(e[1], f), subst(e[2], f))


def instantiate(words):
    """Rules gathered on stand-ins (one shape whatever the words), then each
    stand-in replaced by its word and the flag's by the transfer asset's."""
    r = rules([stand_in(i) for i in range(WORDS)] + [FLAG_STAND_IN])
    sets, which = r.sets()
    back = {stand_in(k): words[k] for k in range(WORDS)}
    back[FLAG_STAND_IN] = token(words)
    exprs = [subst(e, lambda v: back.get(v, v)) for e, _ in r.rules]
    return exprs, sets, which
