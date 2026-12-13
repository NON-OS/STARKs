# NONOS Operating System (AGPL-3.0-or-later)
"""The 35-byte transcript of Keccak35 proofs (stark8/src/transcript_wide).

W(x) = K(x || 0x00) || K(x || 0x01)[:3], a 280-bit digest. Absorbing sets
s <- W(s || data); draw i after an absorb is K(s || BE64(i) || 0x02); a grind
nonce n of g bits needs K(s || BE64(n) || 0x03) to start with g zero bits,
and is then absorbed."""

from field import P
from keccak import keccak256


def wide(x: bytes) -> bytes:
    return keccak256(x + b"\x00") + keccak256(x + b"\x01")[:3]


def be64(x):
    return x.to_bytes(8, "big")


class WideTranscript:
    def __init__(self, label: bytes):
        self.state = wide(bytes(35) + label)
        self.counter = 0

    def absorb(self, data: bytes):
        self.state = wide(self.state + data)
        self.counter = 0

    def absorb_fp3(self, xs):
        self.absorb(b"".join(be64(c) for x in xs for c in x))

    def squeeze(self):
        out = keccak256(self.state + be64(self.counter) + b"\x02")
        self.counter += 1
        return out

    def draw_fp3(self):
        while True:
            b = self.squeeze()
            w = [int.from_bytes(b[8 * i:8 * i + 8], "big") for i in range(3)]
            if all(v < P for v in w):
                return tuple(w)

    def draw_index(self, bits):
        return int.from_bytes(self.squeeze()[:8], "big") & ((1 << bits) - 1)

    def check_grind(self, nonce, bits):
        lead = int.from_bytes(keccak256(self.state + be64(nonce) + b"\x03")[:8], "big")
        ok = bits <= 64 and (bits == 0 or lead >> (64 - bits) == 0)
        self.absorb(be64(nonce))
        return ok
