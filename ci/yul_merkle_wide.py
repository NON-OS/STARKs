# NONOS Operating System (AGPL-3.0-or-later)
"""The walk and the tree of ci/gen_yul_merkle.py for the T2 set: 35-byte W
digests (stark8::hash::Keccak35). A queued node is two words, the first 32
bytes of its digest, then its last three at the top of a word with the heap
index below. A node hashes at $leaf (the leaf scratch, free during the
walk) as c0 || c1 || tag, 71 bytes: K with tag 0, then the tag set to 1 and
K again, the second cut to its first three bytes."""

from string import Template

UNROLL = 8
STEP = """                    {
                        let olo := mload(qr)
                        let ohi := and(mload(add(qr, 32)), $hi)
                        let slo := 0
                        let shi := 0
                        switch eq(and(mload(add(qr, 96)), $idx), xor(i, 1))
                        case 0 {
                            slo := calldataload(cp)
                            shi := and(calldataload(add(cp, 32)), $hi)
                            cp := add(cp, 35)
                            qr := add(qr, 64)
                        }
                        default {
                            slo := mload(add(qr, 64))
                            shi := and(mload(add(qr, 96)), $hi)
                            qr := add(qr, 128)
                        }
                        switch and(i, 1)
                        case 0 { mstore($leaf, olo) mstore($leaf32, ohi) mstore($leaf35, slo) mstore($leaf67, shi) }
                        default { mstore($leaf, slo) mstore($leaf32, shi) mstore($leaf35, olo) mstore($leaf67, ohi) }
                        mstore(qw, keccak256($leaf, 71))
                        mstore8($leaf70, 1)
                        mstore(add(qw, 32), or(and(keccak256($leaf, 71), $hi), shr(1, i)))
                        qw := add(qw, 64)
                        i := and(mload(add(qr, 32)), $idx)
                    }
"""
WALK = ("                for {} gt(i, 1) {} {\n"
        + "                    if lt(i, 2) { break }\n".join([STEP] * UNROLL)
        + "                }\n")

TREE = Template("""                mstore(add(out, shl(5, $ft)), at)
$keysblock                // The queue at $queue, cleared of the nodes of the last tree: each node two
                // words, the first 32 bytes of its digest, then its last three over its heap
                // index (2^d + i), a level ascending and then the level above, so a
                // sibling of a node, if queued, is next.
                calldatacopy($queue, calldatasize(), sub(top, $queue))
                let qw := $queue
                let prev := not(0)
                for { let k := 0 } lt(k, $q) { k := add(k, 1) } {
                    let key := mload(add($keys, shl(5, k)))
                    let v := shr(5, key)
                    if iszero(eq(v, prev)) {
                        calldatacopy($leaf, add(base, at), $lw)
                        // The salt, two words below p, as the native decoder refuses any other.
                        if or(gt(shr(192, mload($leaf)), 0xFFFFFFFF00000000),
                              gt(and(shr(128, mload($leaf)), 0xFFFFFFFFFFFFFFFF), 0xFFFFFFFF00000000)) { revert(0, 0) }
                        mstore8(add($leaf, $lw), 0)
                        mstore(qw, keccak256($leaf, $lw1))
                        mstore8(add($leaf, $lw), 1)
                        mstore(add(qw, 32), or(and(keccak256($leaf, $lw1), $hi), add($dtop, v)))
                        qw := add(qw, 64)
                        at := add(at, $lw)
                        prev := v
                    }
                    mstore(add(out, shl(5, add($qt, and(key, 31)))), sub(at, $lw))
                }
                // Pop a node; its sibling is the next node or the next digest on the wire;
                // push the parent. The walk ends at heap index 1, the root. Reads past
                // the proof are refused once, by the length check at the end.
                let qr := $queue
                let i := and(mload($queue1), $idx)
                let cp := add(base, at)
@WALK@
                at := sub(cp, base)
                if gt(qw, top) { top := qw }
                if iszero(and(eq(mload(qr), calldataload(add(base, $r))),
                              eq(and(mload(add(qr, 32)), $hi), and(calldataload(add(base, $r32)), $hi)))) { revert(0, 0) }
""".replace("@WALK@\n", WALK))
