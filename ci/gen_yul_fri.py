# NONOS Operating System (AGPL-3.0-or-later)
"""The T1 verifier's FRI checks in Yul, a measurement beside evm/vyper/t1_fri.vy:
the same layers, folds and last layer, read from calldata. The fold's inverse
DFT is the radix-2 network of ci/vyq_fold.py, its values in memory slots at
constant offsets, clear of Yul's stack limit, reduced lazily; its first
butterflies read the leaf from calldata and check each value below p, and
the Horner in r that follows is inline.

    python3 ci/gen_yul_fri.py [--check]

Writes evm/src/T1Fri.sol; with --check, exits 1 if it differs."""

import os

import vyq_fold
from t1shape import AT, FOLDS, LAST, LOG_L, OFFS, Q, SPLIT
from vyq import S3, SINV, TBL
from vygen import P, ROOT, emit
from yul_fri import HEAD

OUT = os.path.join(ROOT, "evm", "src", "T1Fri.sol")


# The tables from 0x80, where Solidity would allocate (this part allocates
# nothing), the fold's slots after them.
TBL0, PX = 0x80, "0xFFFFFFFF00000001"
BUF = TBL0 + 32 * len(TBL)
# Last-layer coefficients a term of its sum (text()).
LAST_BLOCK = 4


def m(i):
    return f"mload({BUF + 32 * i})"


def fft(slots, w, fresh, lines, bound):
    """out[j] = sum_k slots[k] w^(jk) on memory slots, reduced lazily: a sum
    is a plain add, a difference adds the multiple of p above its subtrahend,
    and only a twiddle's product is reduced. bound[s] is slot s's bound in
    multiples of p. A slot named ("in", a) is the leaf's value at calldata
    offset o + a, read and checked below p where it is first used."""
    n = len(slots)
    if n == 1:
        return slots
    e = fft(slots[0::2], w * w % P, fresh, lines, bound)
    o = fft(slots[1::2], w * w % P, fresh, lines, bound)
    out = [None] * n
    for j in range(n // 2):
        c = pow(w, j, P)
        a, b = fresh(), fresh()
        if isinstance(e[j], tuple):
            # The first butterflies: two canonical inputs, read from calldata.
            lines.append(f"{{ let x := shr(192, calldataload(add(o, {e[j][1]}))) "
                         f"let y := shr(192, calldataload(add(o, {o[j][1]}))) "
                         f"bad := or(bad, or(gt(x, {P - 1}), gt(y, {P - 1}))) "
                         f"mstore({BUF + 32 * a}, add(x, y)) mstore({BUF + 32 * b}, add(x, sub({PX}, y))) }}")
            bound[a] = bound[b] = 2
        else:
            tv, tb = (m(o[j]), bound[o[j]]) if c == 1 else (f"mulmod({m(o[j])}, {c}, {PX})", 1)
            lines.append(f"{{ let x := {m(e[j])} let y := {tv} mstore({BUF + 32 * a}, add(x, y)) "
                         f"mstore({BUF + 32 * b}, add(x, sub({tb * P}, y))) }}")
            bound[a] = bound[b] = bound[e[j]] + tb
        out[j], out[j + n // 2] = a, b
    return out


def mul3(x, y, out, reduce=True):
    """Yul for out := x y in F_p[X]/(X^3 - 2), reduced mod p or, with
    reduce False, left as the sum of the products."""
    (a0, a1, a2), (b0, b1, b2) = x, y
    r = (lambda v: f"mod({v}, {PX})") if reduce else (lambda v: v)
    return (f"{out[0]} := {r(f'add(mul({a0}, {b0}), shl(1, add(mul({a1}, {b2}), mul({a2}, {b1}))))')} "
            f"{out[1]} := {r(f'add(add(mul({a0}, {b1}), mul({a1}, {b0})), shl(1, mul({a2}, {b2})))')} "
            f"{out[2]} := {r(f'add(add(mul({a0}, {b2}), mul({a1}, {b1})), mul({a2}, {b0}))')}")


def dft(lines):
    """The three inverse DFTs of the leaf (value k, coordinate c at
    16 + 8 (3k + c)) into memory slots: each coordinate slots, the bound of
    every slot in multiples of p, and the slot count."""
    n, bound = [24], {}

    def fresh():
        n[0] += 1
        return n[0] - 1
    g = [fft([("in", 16 + 8 * (3 * k + c)) for k in range(8)], vyq_fold.ZETA_INV, fresh, lines, bound)
         for c in range(3)]
    assert max(bound.values()) * P < 1 << 67
    return g, bound, n[0]


def horner_plan(slot):
    """Which of the seven Horner steps reduce, highest coefficient first, for
    slots below slot p. The running value is below 2^bits; a step multiplies
    it by r (below p, p = 2^64 - 2^32 + 1) in a sum of five products, below
    2^(bits + 64 + 2.33), then adds a slot: below 2^(bits + 67). Reduced, a
    step leaves below p + slot p. A step is reduced only when the products
    of the next step would not stay below 2^256; the sum of the last step
    goes to mulmod as it stands."""
    bits, top, low = (slot * P).bit_length(), 256 - 64 - 3, ((slot + 1) * P).bit_length()
    assert bits >= 64 and low <= top
    plan = []
    for j in reversed(range(7)):
        out = bits + 64 + 3
        reduce = j > 0 and out > top
        bits = low if reduce else out
        assert bits <= top or j == 0
        plan.append(reduce)
    assert bits < 256
    return plan


def fold():
    """Yul folding the leaf at o with r into e: the inverse DFT, then the
    Horner in r (horner_plan), then the division by 8."""
    lines = []
    g, bound, n = dft(lines)
    lines.append(" ".join(f"e{c} := {m(g[c][7])}" for c in range(3)))
    for j, reduce in zip(reversed(range(7)), horner_plan(max(bound.values()))):
        lines.append("{ let t0 := 0 let t1 := 0 let t2 := 0 "
                     + mul3(("e0", "e1", "e2"), ("r0", "r1", "r2"), ("t0", "t1", "t2"), reduce) + " "
                     + " ".join(f"e{c} := add(t{c}, {m(g[c][j])})" for c in range(3)) + " }")
    lines.append(" ".join(f"e{c} := mulmod(e{c}, {vyq_fold.INV8}, {PX})" for c in range(3)))
    return lines, n


def text():
    vyq_fold.check()
    body, slots = fold()
    fold_body = [" " * 16 + ln for ln in body]
    pad = " " * 20
    tbl = "\n".join(f"            mstore({TBL0 + 32 * i}, {v})" for i, v in enumerate(TBL))
    last = BUF + 32 * slots
    # Calldata: selector, the proof's pointer, then offs, pos, es and betas in place.
    offs, pos = 36, 36 + 32 * OFFS
    es, betas = pos + 32 * Q, pos + 32 * 4 * Q
    # The last layer, unrolled at constant addresses: three lazy sums over
    # the powers of y, LAST_BLOCK coefficients a term, y^j (c_j + y c_(j+1)
    # + ...): an inner sum is below LAST_BLOCK 2^128, a term below
    # LAST_BLOCK 2^192, the sum of all below 2^199; each coordinate reduced
    # once.
    pad = " " * 16
    nb = LAST_BLOCK
    assert LAST % nb == 0 and LAST * (1 << 192) < 1 << 256
    c = lambda j, d: f"mload({last + 96 * j + 32 * d})"
    hl = [pad + "let yj := 1"]
    for s in range(2, nb + 1):
        hl.append(pad + f"let y{s} := mulmod(y{s - 1 if s > 2 else ''}, y, {PX})")
    powv = ["", "y"] + [f"y{s}" for s in range(2, nb + 1)]
    hl.append(pad + " ".join(f"let h{d} := 0" for d in range(3)))
    for j in range(0, LAST, nb):
        for d in range(3):
            inner = c(j, d)
            for s in range(1, nb):
                inner = f"add({inner}, mul({powv[s]}, {c(j + s, d)}))"
            hl.append(pad + f"h{d} := add(h{d}, mul({inner}, yj))")
        if j + nb < LAST:
            hl.append(f"{pad}yj := mulmod(yj, {powv[nb]}, {PX})")
    hl.append(pad + " ".join(f"h{d} := mod(h{d}, {PX})" for d in range(3)))
    horner = "\n".join(hl)
    # Each fold written out, its layer l a constant in every offset and
    # shift, its coset's inverse SINV[l] a literal.
    pad8 = " " * 16
    layers = []
    for l in range(FOLDS):
        sh = LOG_L - 3 - 3 * l
        low = f"and(p, {(1 << sh) - 1})"
        ex = f"and(sub({1 << LOG_L}, {low if l == 0 else f'shl({3 * l}, {low})'}), {(1 << LOG_L) - 1})"
        layers += [pad8 + "{",
                   f"{pad8}    let o := add(base, calldataload(add({offs + 32 * Q * (2 + l)}, shl(5, k))))",
                   f"{pad8}    {{ let t := calldataload(add(o, add(16, mul(24, and(shr({sh}, p), 7))))) "
                   f"bad := or(bad, iszero(and(and(eq(shr(192, t), e0), eq(and(shr(128, t), 0xFFFFFFFFFFFFFFFF), e1)), "
                   f"eq(and(shr(64, t), 0xFFFFFFFFFFFFFFFF), e2)))) }}",
                   f"{pad8}    let r0 := 0 let r1 := 0 let r2 := 0",
                   f"{pad8}    {{",
                   f"{pad8}        let ex := {ex}",
                   f"{pad8}        let xi := mulmod({SINV[l]}, mload(add({TBL0}, shl(5, and(ex, 63)))), {PX})",
                   f"{pad8}        xi := mulmod(xi, mload(add({TBL0}, shl(5, add(64, and(shr(6, ex), 63))))), {PX})",
                   f"{pad8}        xi := mulmod(xi, mload(add({TBL0}, shl(5, add(128, shr(12, ex))))), {PX})",
                   f"{pad8}        r0 := mulmod(calldataload({betas + 96 * l}), xi, {PX})",
                   f"{pad8}        r1 := mulmod(calldataload({betas + 96 * l + 32}), xi, {PX})",
                   f"{pad8}        r2 := mulmod(calldataload({betas + 96 * l + 64}), xi, {PX})",
                   f"{pad8}    }}"]
        layers += [" " * 4 + ln for ln in fold_body]
        layers.append(pad8 + "}")

    # The last layer's coefficients, each checked below p and stored,
    # straight-line.
    lastload = "\n".join(f"                {{ let v := shr(192, calldataload(add(la, {8 * j}))) bad := or(bad, gt(v, {P - 1})) "
                         f"mstore({last + 32 * j}, v) }}" for j in range(3 * LAST))
    if SPLIT:
        lastload = ""
    return HEAD.substitute(lastload=lastload, offs=offs, pos=pos, es=es, betas=betas, tbl=tbl, tbl0=hex(TBL0), buf=hex(BUF), lastp=hex(last),
                           s3=S3, noffs=OFFS, q=Q, nes=3 * Q, nbetas=3 * FOLDS,
                           nlast=3 * LAST, at_last=AT["LAST"], folds=FOLDS, eysh=3 * FOLDS,
                           eymask=(1 << (LOG_L - 3 * FOLDS)) - 1, horner=horner, nlast_c=LAST, lastb=LAST_BLOCK,
                           layers="\n".join(layers))

def split(src):
    """FRI without the last layer: per query its point y and its last fold,
    four words at OUT + 128 k, returned for the two last-layer parts
    (ci/gen_yul_last.py); the coefficients are range-checked there."""
    head, rest = src.split("                // The last layer at its point", 1)
    rest = rest.split("                bad := or(bad, iszero(and(and(eq(h0, e0), eq(h1, e1)), eq(h2, e2))))\n", 1)[1]
    ylines = [ln for ln in src.split("\n") if ln.startswith("                let ey :=") or
              ln.startswith("                let y :=") or ln.startswith("                y := mulmod(y,")]
    out = BUF + 32 * fold()[1]
    # The address of the next output in a word past the outputs: k itself sits
    # too deep in the stack this late in the loop.
    at = out + 128 * Q
    keep = (["                // The last layer at its point y: y and the last fold returned.",
             "                {", "                    let y := 0"] + ["    " + ln.replace("let y :=", "y :=") for ln in ylines] + [
            f"                    let o := mload({at}) mstore({at}, add(o, 128))",
            "                    mstore(o, y) mstore(add(o, 32), e0) mstore(add(o, 64), e1) mstore(add(o, 96), e2)",
            "                }\n"])
    src = head + "\n".join(keep) + rest
    src = src.replace("            let bad := 0\n", f"            let bad := 0\n            mstore({at}, {out})\n", 1)
    # The words leave by return() alone: a declared memory array would take
    # the stack slots the folds need.
    src = src.replace(" external pure returns (bool ok) {", " external pure {")
    src = src.replace("            if bad { revert(0, 0) }\n            ok := 1",
                      f"            if bad {{ revert(0, 0) }}\n            return({out}, {128 * Q})")
    src = src.replace("each\n/// radix-8 fold the next layer's, the last fold the last layer at its point.",
                      "each\n/// radix-8 fold equal to the next layer; per query its point y and last\n/// fold returned, 4 words, not declared to the ABI.")
    return src


if __name__ == "__main__":
    emit([(OUT, split(text()) if SPLIT else text())])
