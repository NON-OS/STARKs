# NONOS Operating System (AGPL-3.0-or-later)
"""Malformed NPW1 at the guards of the wasm prover: np_prove_witness of the
nox_prove_wasm build, under wasmtime with a capped memory, a fresh instance
for each case. Starting from the user transfer of spec/t1-user, the cases
move the counts that size an allocation (the bound list, the spent list) to
their caps and past them, cut the bytes at every field, add bytes, change
the header and the dummy flags, and probe the sizes the ABI takes.

A case passes when the call returns (no trap, no growth past the cap), the
NPW1 buffer reads back all zero, and the answer is the one expected: a
refusal, or a proof where the bytes are a valid transfer. The native parser
gives the expected parse (`parse_native`, from t1lab), so a count read one
way on wasm32 and another on x86-64 is a failure too.

    python3 ci/npw_redteam.py WASM PARSE_BIN

WASM is target/wasm32-unknown-unknown/release/nox_prove_wasm.wasm; PARSE_BIN
prints, for an NPW1 file, whether the native parser takes it."""
import os
import struct
import subprocess
import sys
import tempfile

import wasmtime

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..")
P = 2**64 - 2**32 + 1
DEPTH, INSERT_DEPTH, QUEUE, WORDS, MAX_SPENT = 26, 23, 4, 80, 1024
CAP = 1 << 30


def fields():
    """(name, words) of the user NPW1, in order, before the bound list."""
    out = [("sk", 4), ("asset", 3)]
    for i in range(2):
        out += [(f"in{i}.dummy", 1), (f"in{i}.v", 1), (f"in{i}.r", 3), (f"in{i}.pos", 1),
                (f"in{i}.seed", 4), (f"in{i}.path", 4 * DEPTH)]
    for j in range(3):
        out += [(f"out{j}.t", 4), (f"out{j}.v", 1)]
    return out + [("n", 1), ("insert", 4 * INSERT_DEPTH), ("queue", 4 * QUEUE)]


def split(b):
    """The words of `b` after its header, and where each field starts."""
    w = [struct.unpack_from("<Q", b, 8 + 8 * k)[0] for k in range((len(b) - 8) // 8)]
    at, pos = {}, 0
    for name, n in fields():
        at[name] = pos
        pos += n
    at["nb"] = pos
    nb = w[pos]
    at["bound"] = pos + 1
    at["fees"] = pos + 1 + 2 * nb
    at["roots"] = at["fees"] + 4
    at["ns"] = at["roots"] + 8
    at["spent"] = at["ns"] + 1
    return w, at


def join(head, w):
    return head + b"".join(struct.pack("<Q", x) for x in w)


def run(engine, module, npw, entropy=b"\x11" * 32, cap=1 << 17, out=True, abi=None):
    store = wasmtime.Store(engine)
    store.set_limits(memory_size=CAP)
    # env.np_phase, the progress hook: 1 at every phase, so no proof stops early.
    phase = wasmtime.Func(store, wasmtime.FuncType([wasmtime.ValType.i32()], [wasmtime.ValType.i32()]), lambda ph: 1)
    ex = wasmtime.Instance(store, module, [phase]).exports(store)
    mem = ex["memory"]
    if abi:
        return abi(store, ex), mem.size(store)
    p = ex["np_alloc"](store, max(len(npw), 1))
    mem.write(store, npw, p)
    e = ex["np_alloc"](store, 64)
    mem.write(store, entropy, e)
    o = ex["np_alloc"](store, cap) if out else 0
    try:
        r = ex["np_prove_witness"](store, p, len(npw), e, len(entropy), o, cap)
    except wasmtime.Trap as t:
        return ("trap", str(t).splitlines()[0]), mem.size(store)
    zero = bytes(mem.read(store, p, p + len(npw))) == bytes(len(npw))
    return (r, zero), mem.size(store)


TOP = 2**32


def abi(engine, module, b, npw_p=None, npw_len=None, ent_p=None, ent_len=32, out_p=None,
        cap=1 << 17):
    """np_prove_witness with one pointer or length moved: its answer, whether
    out kept its sentinel, and whether the npw buffer (in memory) is zero."""
    store = wasmtime.Store(engine)
    store.set_limits(memory_size=CAP)
    # env.np_phase, the progress hook: 1 at every phase, so no proof stops early.
    phase = wasmtime.Func(store, wasmtime.FuncType([wasmtime.ValType.i32()], [wasmtime.ValType.i32()]), lambda ph: 1)
    ex = wasmtime.Instance(store, module, [phase]).exports(store)
    mem = ex["memory"]
    p = ex["np_alloc"](store, len(b))
    mem.write(store, b, p)
    e = ex["np_alloc"](store, 64)
    mem.write(store, b"\x11" * 64, e)
    o = ex["np_alloc"](store, 1 << 17)
    mem.write(store, b"\xaa" * (1 << 17), o)
    args = (p if npw_p is None else npw_p, len(b) if npw_len is None else npw_len,
            e if ent_p is None else ent_p, ent_len, o if out_p is None else out_p, cap)
    try:
        r = ex["np_prove_witness"](store, *args)
    except wasmtime.Trap:
        return "trap", False, False
    kept = bytes(mem.read(store, o, o + (1 << 17))) == b"\xaa" * (1 << 17)
    zero = bytes(mem.read(store, p, p + len(b))) == bytes(len(b))
    return r, kept, zero


# Ranges past memory or past 2^32, for each pointer: a code back, no
# trap, out untouched, and npw zeroed when it lies in memory (False: npw
# itself is the range out of memory, and is left alone).
ABI = [("npw ptr + len passes 2^32", dict(npw_p=TOP - 16), False),
       ("npw len 2^32 - 1", dict(npw_len=TOP - 1), False),
       ("npw past memory", dict(npw_p=TOP - 4096, npw_len=16), False),
       ("entropy ptr + len passes 2^32", dict(ent_p=TOP - 8, ent_len=16), True),
       ("entropy past memory", dict(ent_p=TOP - 4096), True),
       ("out ptr + cap passes 2^32", dict(out_p=TOP - 64, cap=TOP - 1), True),
       ("out past memory", dict(out_p=TOP - 4096), True),
       ("entropy 15 bytes", dict(ent_len=15), True),
       ("entropy 65 bytes", dict(ent_len=65), True)]


def native(parse_bin, npw, d):
    path = os.path.join(d, "case.npw")
    with open(path, "wb") as f:
        f.write(npw)
    out = subprocess.run([parse_bin, path], capture_output=True, text=True)
    return out.stdout.strip()


def cases(b):
    head = b[:8]
    w, at = split(b)
    yield "honest", b, "proof"
    # Counts that size an allocation, read below p: at the cap, past it, and
    # past 2^32 (a usize is 32 bits on wasm32), with the words present or not.
    for name, cap in (("nb", WORDS), ("ns", MAX_SPENT)):
        for v in (cap - 1, cap, cap + 1, 2**32, 2**32 + w[at[name]], 2**32 + 1, P - 1):
            x = list(w)
            x[at[name]] = v
            yield f"{name}={v:#x}, words as before", join(head, x), "refuse"
    # A bound index past 2^32 that is a word index modulo 2^32.
    if w[at["nb"]] > 0:
        x = list(w)
        x[at["bound"]] = 2**32 + x[at["bound"]]
        yield "bound index 2^32 + i", join(head, x), "refuse"
    # Every cut at a word boundary, and inside the last word.
    for k in range(0, len(b) - 1, 8):
        yield f"cut at {k}", b[:k], "refuse"
    yield "cut inside the last word", b[:-3], "refuse"
    for extra in (b"\x00", b"\x00" * 8, b"\xff" * 8):
        yield f"{len(extra)} trailing bytes", b + extra, "refuse"
    for i, v in ((4, 2), (6, 32), (6, 0), (7, 1)):
        h = bytearray(head)
        h[i] = v
        yield f"header byte {i} = {v}", bytes(h) + b[8:], "refuse"
    for v in (2, 3, P - 1, P):
        x = list(w)
        x[at["in0.dummy"]] = v
        yield f"dummy flag {v:#x}", join(head, x), "refuse"
    x = list(w)
    x[at["fees"]] = P
    yield "fee word at p", join(head, x), "refuse"


def main():
    if len(sys.argv) != 3:
        print(__doc__)
        return 2
    wasm, parse_bin = sys.argv[1:]
    b = open(os.path.join(ROOT, "spec/t1-user/witness.npw"), "rb").read()
    engine = wasmtime.Engine()
    module = wasmtime.Module.from_file(engine, wasm)
    bad, peak = 0, {}
    (r, _) = run(engine, module, b)
    honest = isinstance(r[0], int) and r[0] > 0 and r[1] is True
    print(f"honest: {'accepted' if honest else 'refused'}")
    if not honest:
        return 1
    with tempfile.TemporaryDirectory() as d:
        for name, npw, want in cases(b):
            (r, pages) = run(engine, module, npw)
            nat = native(parse_bin, npw, d)
            ok = r[0] != "trap" and r[1] is True
            if want == "proof":
                ok = ok and r[0] > 0
                peak["honest"] = pages
            else:
                ok = ok and r[0] < 0
            # The native parse agrees: what wasm refuses at parse (-1), so does it.
            ok = ok and (r[0] == -1) == (nat == "refused")
            peak[name] = pages
            if not ok:
                bad += 1
                print(f"FAIL {name}: wasm {r}, native {nat}")
        for name, kw, npw_in in ABI:
            r, kept, zero = abi(engine, module, b, **kw)
            ok = r != "trap" and r < 0 and kept and (zero or not npw_in)
            peak[name] = 0
            if not ok:
                bad += 1
                print(f"FAIL {name}: {r}, out kept {kept}, npw zeroed {zero}")
        n = len(peak)
        top = max(v for k, v in peak.items() if k != "honest")
        # The honest proof with a cap one short: its length back, nothing written.
        r, kept, zero = abi(engine, module, b, cap=1)
        if not (isinstance(r, int) and r > 1 and kept and zero):
            bad += 1
            print(f"FAIL cap one short: {r}, out kept {kept}, npw zeroed {zero}")
        print(f"{n} cases, {bad} failing; pages at most {top} on refusals, {peak.get('honest')} on the honest proof")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
