# NONOS Operating System (AGPL-3.0-or-later)
"""Keccak-256 Merkle trees (stark8/src/merkle.rs). A leaf hashes its salt and
row as big-endian u64s; a node hashes its 2^a children's digests in order;
each level takes a bits of the index, the top level what is left."""

from keccak import keccak256
from wire import path_len


def leaf(salt, row):
    return keccak256(b"".join(v.to_bytes(8, "big") for v in list(salt) + list(row)))


def verify(root, i, h, path, depth, log_arity):
    if i >> depth or len(path) != path_len(depth, log_arity):
        return False
    a, d, at = max(log_arity, 1), depth, 0
    while d > 0:
        b = min(a, d)
        g = (1 << b) - 1
        sib = path[at:at + g]
        own = i & g
        h = keccak256(b"".join(sib[:own]) + h + b"".join(sib[own:]))
        at, i, d = at + g, i >> b, d - b
    return h == root
