# NONOS Operating System (AGPL-3.0-or-later)
"""The Fiat-Shamir transcript: a 32-byte Keccak chain (stark8/src/transcript.rs).

Absorbing sets s <- H(s || 0x00 || data); draw i after an absorb squeezes
H(s || 0x01 || BE64(i)); a grind nonce n of g bits needs H(s || 0x02 ||
BE64(n)) to start with g zero bits, and is then absorbed."""

from field import P
from keccak import keccak256


def be64(x):
    return x.to_bytes(8, "big")


class Transcript:
    def __init__(self, label: bytes):
        self.state = keccak256(bytes(32) + b"\x00" + label)
        self.counter = 0

    def absorb(self, data: bytes):
        self.state = keccak256(self.state + b"\x00" + data)
        self.counter = 0

    def absorb_fp3(self, xs):
        self.absorb(b"".join(be64(c) for x in xs for c in x))

    def squeeze(self):
        out = keccak256(self.state + b"\x01" + be64(self.counter))
        self.counter += 1
        return out

    def draw_fp3(self):
        """The first three words of one squeezed block, all below p, or the
        whole block again."""
        while True:
            b = self.squeeze()
            w = [int.from_bytes(b[8 * i:8 * i + 8], "big") for i in range(3)]
            if all(v < P for v in w):
                return tuple(w)

    def draw_index(self, bits):
        b = self.squeeze()
        return int.from_bytes(b[:8], "big") & ((1 << bits) - 1)

    def check_grind(self, nonce, bits):
        h = keccak256(self.state + b"\x02" + be64(nonce))
        lead = int.from_bytes(h[:8], "big")
        ok = bits <= 64 and (bits == 0 or lead >> (64 - bits) == 0)
        self.absorb(be64(nonce))
        return ok
