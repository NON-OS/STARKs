# NONOS Operating System (AGPL-3.0-or-later)
"""What fixes a proof's shape before any value is read: the domains and caps
format 8 gives an AIR, its row constraints, and the transcript's opening
absorbs (stark8/src/stark/domain.rs, caps.rs, rowsets.rs, mod.rs)."""

from keccak import keccak256
from transcript import Transcript, be64
from transcript_wide import WideTranscript

# The random-row margin of format 8 (stark8 caps::FORMAT8); the identity
# names a margin when it is not this one or when DEEP pairs its coefficients,
# as every named set does.
FORMAT8_MARGIN = 2


def domains(air, p):
    """The shape format 8 gives `air` under `p` (the set and its caps), or
    None beyond the caps."""
    lr, md, q = air.log_rows, air.max_degree, p["queries"]
    n, zk = 1 << lr, 2 * q + p.get("zk_margin", FORMAT8_MARGIN)
    stride = n - (q + 1)
    nr = len(row_constraints(air))
    caps = (1 <= lr <= p["max_log_rows"] and lr + p["log_blowup"] <= p["max_log_domain"]
            and 1 <= md <= p["max_degree"]
            and air.constraints + nr + len(air.boundaries()) <= p["max_constraints"])
    if not caps or stride <= 0 or n < zk + 2:
        return None
    if any(len(c) & (len(c) - 1) or len(c) > n for c in air.periodic()):
        return None
    if any(r > n - zk - 1 or c >= air.width for c, r, _ in air.boundaries()):
        return None
    sets, rc = row_sets(air), row_constraints(air)
    if any(not s or len(set(s)) != len(s) or max(s) >= n - zk - 1 for s in sets) \
            or any(k >= len(sets) for k in rc) \
            or sum(len(s) for s in sets) > p["max_row_set_rows"]:
        return None
    deg = max(md * (n - 1) + zk + 1 - n, n - 2)
    log_l = lr + p["log_blowup"]
    log_d = log_l - p["log_blowup"]
    folds = min(-(-max(log_d - p["final_log"], 0) // 3), log_d // 3)
    return {"n": n, "zk": zk, "stride": stride, "chunks": -(-(deg + 1) // stride),
            "log_l": log_l, "folds": folds, "last": 1 << (log_d - 3 * folds)}


def row_sets(air):
    """Rows on which a row constraint holds; none unless the AIR has some."""
    return air.row_sets() if hasattr(air, "row_sets") else []


def row_constraints(air):
    """For each row constraint, the index of its set."""
    return air.row_constraints() if hasattr(air, "row_constraints") else []


def start(air, p):
    # Keccak35 proofs: the 35-byte transcript, every digest absorbed as 35 bytes.
    wide = p.get("digest_bytes") == 35
    t = WideTranscript(b"NONOS-STARK8") if wide else Transcript(b"NONOS-STARK8")
    dg = (lambda h: h + bytes(3)) if wide else (lambda h: h)
    keys = ("log_blowup", "queries", "query_grind", "commit_grind", "deep_grind",
            "final_log", "log_arity")
    margin, pairs = p.get("zk_margin", FORMAT8_MARGIN), p.get("pair_gammas", 0)
    t.absorb(b"".join(p[k].to_bytes(4, "big") for k in keys)
             + (margin.to_bytes(4, "big") if margin != FORMAT8_MARGIN or pairs else b"")
             + ((1).to_bytes(4, "big") if pairs else b""))
    t.absorb(b"".join(be64(v) for v in (air.width, air.log_rows, air.max_degree,
                                        air.constraints)))
    t.absorb(air.statement())
    t.absorb(dg(keccak256(b"".join(be64(len(c)) + b"".join(be64(v) for v in c)
                                   for c in air.periodic()))))
    rc = row_constraints(air)
    if rc:
        sets = row_sets(air)
        t.absorb(dg(keccak256(be64(len(sets)) + b"".join(be64(len(s)) + b"".join(be64(r) for r in s)
                                                         for s in sets)
                              + be64(len(rc)) + b"".join(be64(k) for k in rc))))
    return t
