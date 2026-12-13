# NONOS Operating System (AGPL-3.0-or-later)
"""Keccak-256 Merkle trees (stark8/src/merkle.rs). A leaf hashes its salt and
row as big-endian u64s; a node hashes its 2^a children's digests in order;
each level takes a bits of the index, the top level what is left. With
dig < 32 every digest is Keccak-256 cut to its first dig bytes, the rest
zero (stark8::hash::Keccak25 for 25). With dig = 35 a digest is the 280-bit
W of transcript_wide.py (stark8::hash::Keccak35), a node W of the digests of its children,
35 bytes."""

from keccak import keccak256
from transcript_wide import wide
from wire import path_len


def cut(h, dig=32):
    return h[:dig] + bytes(32 - dig)


def leaf(salt, row, dig=32):
    data = b"".join(v.to_bytes(8, "big") for v in list(salt) + list(row))
    return wide(data) if dig == 35 else cut(keccak256(data), dig)


def node(children, dig=32):
    return wide(b"".join(children)) if dig == 35 else cut(keccak256(b"".join(children)), dig)


def verify(root, i, h, path, depth, log_arity, dig=32):
    if i >> depth or len(path) != path_len(depth, log_arity):
        return False
    a, d, at = max(log_arity, 1), depth, 0
    while d > 0:
        b = min(a, d)
        g = (1 << b) - 1
        sib = path[at:at + g]
        own = i & g
        h = node(sib[:own] + [h] + sib[own:], dig)
        at, i, d = at + g, i >> b, d - b
    return h == root
