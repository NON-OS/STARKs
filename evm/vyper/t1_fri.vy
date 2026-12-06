# pragma version 0.4.3
# SPDX-License-Identifier: AGPL-3.0-or-later
# NONOS Operating System
"""
@title The T1 transfer verifier's FRI folds (generated)
@notice Written by ci/gen_vyper_queries.py. Every last-layer coefficient
        and FRI value below p; per query, its DEEP value equals layer 0's
        value, each radix-8 fold the next layer's, the last fold the last
        layer at its point. Offsets are
        t1_merkle.vy's, whose roots bind the rows.
"""

import f3
import t1_consts as C

P: constant(uint256) = 18446744069414584321
M: constant(uint256) = 18446744073709551615
SHIFT: constant(uint256) = 7
G12: constant(uint256) = 17492915097719143606
S3: constant(uint256) = 18371408314118145657
# w18^(d 64^t), t = 0, 1, 2 and d < 64: w18^e from e's three base-64 digits.
TBL: constant(uint256[192]) = [1, 9306717745644682924, 12380578893860276750, 17281012580846139006, 6115771955107415310, 12687654034874795207, 12103559344407486379, 9545229478712263999, 17776499369601055404, 6600726831211384266, 14445062887364698470, 10113795093619591961, 8887890778356418594, 742357386438227972, 6993741972983075262, 6243461562242542626, 16207902636198568418, 2256595853584926736, 12476589635029253586, 3473919997582235372, 15893793146607301539, 14547801023392116010, 17394144819286919661, 9871521967515389117, 3736721163568631555, 2450377232595612657, 13611263531302588160, 2618088516567155702, 18380287029711674930, 1322314491510477580, 8896450059169887662, 10588978387823375152, 1532612707718625687, 5347611379376924937, 14657578906487854010, 4551332438677875716, 11843385883086786566, 9650885908679214179, 10623841833520992002, 4770948687875757480, 3333600369887534767, 13378231329662791026, 4341738444423317800, 7428102860801186385, 13419637342411329054, 10575919857144445438, 12389482590940141170, 8187108604538716305, 4070006390860377902, 3074773372225654686, 15288428400168100246, 5623491752533684863, 1443655403569851083, 1497175408492434448, 6906270239259750799, 4768520935846818547, 1735613568137834048, 6741902623141221104, 11079691723890597732, 16154911639713290478, 13607996973628958055, 9948346330258844481, 13131136460550468188, 11317569376173486184, 1, 17492915097719143606, 455906449640507599, 10689527585344587550, 11353340290879379826, 10974926054405199669, 7929139079472734785, 16183393328847243527, 1803076106186727246, 11269704827334556196, 8816101479115663336, 11734520540418511333, 6954937180696424269, 7268991050965080786, 17265430299226314567, 16159632031839892526, 13797081185216407910, 5305946335104800541, 4226351207866543317, 9060710150749164540, 4440654710286119610, 16857776515782462993, 12575777911021027989, 9911176334082456007, 13413385849078745835, 4614624900365733427, 507729239523085166, 6027541398786258401, 6113546424387384073, 5560598344166914554, 238070267178713150, 8160128829169061280, 17870292113338400769, 7064062288245824419, 3755182475706961191, 8899490059687033645, 16505347069079795072, 15394685131369165712, 7652235498811113389, 8430977948648930609, 14430643036723656017, 6123477314712868104, 7907960169056120377, 344532292565681231, 5454617847800030114, 11179163564897949390, 15943337823423308033, 7278166453903751465, 281721071064741919, 15498750236802220867, 18400617802943114059, 9614292125881625041, 6665967936588919331, 3212056938055313712, 8404812978224485596, 1922331621588403112, 10773575572760153082, 9509660359567906370, 13915062534942385413, 1825071948891500245, 4156731661302306550, 1868719290964750033, 11995771582505614226, 6252809993925484067, 1, 549755813888, 70368744161280, 18446744069412487169, 17293822564807737345, 8, 4398046511104, 562949953290240, 18446744069397807105, 9223372032559808513, 64, 35184372088832, 4503599626321920, 18446744069280366593, 18446744052234715141, 512, 281474976710656, 36028797010575360, 18446744068340842497, 18446743931975630881, 4096, 2251799813685248, 288230376084602880, 18446744060824649729, 18446742969902956801, 32768, 18014398509481984, 2305843008676823040, 18446744000695107585, 18446735273321564161, 262144, 144115188075855872, 18446744069414584320, 18446743519658770433, 18446673700670423041, 2097152, 1152921504606846976, 18446744069414584313, 18446739671368073217, 18446181119461294081, 16777216, 9223372036854775808, 18446744069414584257, 18446708885042495489, 18442240469788262401, 134217728, 17179869180, 18446744069414583809, 18446462594437873665, 18410715272404008961, 1073741824, 137438953440, 18446744069414580225, 18444492269600899073, 18158513693329981441, 8589934592, 1099511627520, 18446744069414551553, 18428729670905102337, 16140901060737761281, 68719476736, 8796093020160, 18446744069414322177, 18302628881338728449]
SINV: constant(uint256[3]) = [2635249152773512046, 12421013511830570338, 11143297345130450484]
ONE: constant(uint256) = 1
N18: constant(uint256) = 262144




@external
@view
def fri(last: Bytes[200], layers: Bytes[16248], offs: uint256[135], pos: uint256[26], es: uint256[78], betas: uint256[9]) -> bool:
    tbl: uint256[192] = TBL
    sinv: uint256[3] = SINV
    # Bound, here and below: every index and offset is below 2^24, every
    # value below p, so no unchecked sum or product of two overflows.
    t0: uint256 = convert(extract32(last, 0), uint256)
    t1: uint256 = convert(extract32(last, 24), uint256)
    t2: uint256 = convert(extract32(last, 48), uint256)
    t3: uint256 = convert(extract32(last, 72), uint256)
    t4: uint256 = convert(extract32(last, 96), uint256)
    t5: uint256 = convert(extract32(last, 120), uint256)
    t6: uint256 = convert(extract32(last, 144), uint256)
    t7: uint256 = convert(extract32(last, 168), uint256)
    l0: uint256 = t0 >> 192
    l1: uint256 = (t0 >> 128) & M
    l2: uint256 = (t0 >> 64) & M
    l3: uint256 = t1 >> 192
    l4: uint256 = (t1 >> 128) & M
    l5: uint256 = (t1 >> 64) & M
    l6: uint256 = t2 >> 192
    l7: uint256 = (t2 >> 128) & M
    l8: uint256 = (t2 >> 64) & M
    l9: uint256 = t3 >> 192
    l10: uint256 = (t3 >> 128) & M
    l11: uint256 = (t3 >> 64) & M
    l12: uint256 = t4 >> 192
    l13: uint256 = (t4 >> 128) & M
    l14: uint256 = (t4 >> 64) & M
    l15: uint256 = t5 >> 192
    l16: uint256 = (t5 >> 128) & M
    l17: uint256 = (t5 >> 64) & M
    l18: uint256 = t6 >> 192
    l19: uint256 = (t6 >> 128) & M
    l20: uint256 = (t6 >> 64) & M
    l21: uint256 = t7 >> 192
    l22: uint256 = (t7 >> 128) & M
    l23: uint256 = (t7 >> 64) & M
    assert l0 < P, "canonical"
    assert l1 < P, "canonical"
    assert l2 < P, "canonical"
    assert l3 < P, "canonical"
    assert l4 < P, "canonical"
    assert l5 < P, "canonical"
    assert l6 < P, "canonical"
    assert l7 < P, "canonical"
    assert l8 < P, "canonical"
    assert l9 < P, "canonical"
    assert l10 < P, "canonical"
    assert l11 < P, "canonical"
    assert l12 < P, "canonical"
    assert l13 < P, "canonical"
    assert l14 < P, "canonical"
    assert l15 < P, "canonical"
    assert l16 < P, "canonical"
    assert l17 < P, "canonical"
    assert l18 < P, "canonical"
    assert l19 < P, "canonical"
    assert l20 < P, "canonical"
    assert l21 < P, "canonical"
    assert l22 < P, "canonical"
    assert l23 < P, "canonical"
    for k: uint256 in range(26):
        e0: uint256 = es[unsafe_mul(3, k)]
        e1: uint256 = es[unsafe_add(unsafe_mul(3, k), 1)]
        e2: uint256 = es[unsafe_add(unsafe_mul(3, k), 2)]
        p: uint256 = pos[k]
        r0: uint256 = 0
        r1: uint256 = 0
        r2: uint256 = 0
        f0: uint256 = 0
        f1: uint256 = 0
        f2: uint256 = 0
        for l: uint256 in range(3):
            # Layer l's region starts at 5416 l in layers.
            o: uint256 = unsafe_add(unsafe_sub(offs[unsafe_add(unsafe_mul(26, unsafe_add(2, l)), k)], offs[unsafe_add(132, l)]), unsafe_mul(5416, l))
            sh: uint256 = unsafe_sub(15, unsafe_mul(3, l))
            t: uint256 = convert(extract32(layers, unsafe_add(unsafe_add(o, 16), unsafe_mul(24, (p >> sh) & 7))), uint256)
            assert t >> 192 == e0 and (t >> 128) & M == e1 and (t >> 64) & M == e2, "fold"
            # beta over the leaf's point s_l w18^(i 8^l), by its inverse.
            msk: uint256 = unsafe_sub(ONE << sh, ONE)
            ex: uint256 = unsafe_sub(N18, (p & msk) << unsafe_mul(3, l)) & unsafe_sub(N18, ONE)
            xi: uint256 = unsafe_mul(unsafe_mul(unsafe_mul(sinv[l], tbl[ex & 63]) % P, tbl[unsafe_add(64, (ex >> 6) & 63)]) % P, tbl[unsafe_add(128, ex >> 12)]) % P
            r0 = unsafe_mul(betas[unsafe_mul(3, l)], xi) % P
            r1 = unsafe_mul(betas[unsafe_add(unsafe_mul(3, l), 1)], xi) % P
            r2 = unsafe_mul(betas[unsafe_add(unsafe_mul(3, l), 2)], xi) % P
            w0: uint256 = convert(extract32(layers, unsafe_add(o, 16)), uint256)
            v0: uint256 = (w0 >> 192) & M
            assert v0 < P, "canonical"
            v1: uint256 = (w0 >> 128) & M
            assert v1 < P, "canonical"
            v2: uint256 = (w0 >> 64) & M
            assert v2 < P, "canonical"
            v3: uint256 = (w0 >> 0) & M
            assert v3 < P, "canonical"
            w1: uint256 = convert(extract32(layers, unsafe_add(o, 48)), uint256)
            v4: uint256 = (w1 >> 192) & M
            assert v4 < P, "canonical"
            v5: uint256 = (w1 >> 128) & M
            assert v5 < P, "canonical"
            v6: uint256 = (w1 >> 64) & M
            assert v6 < P, "canonical"
            v7: uint256 = (w1 >> 0) & M
            assert v7 < P, "canonical"
            w2: uint256 = convert(extract32(layers, unsafe_add(o, 80)), uint256)
            v8: uint256 = (w2 >> 192) & M
            assert v8 < P, "canonical"
            v9: uint256 = (w2 >> 128) & M
            assert v9 < P, "canonical"
            v10: uint256 = (w2 >> 64) & M
            assert v10 < P, "canonical"
            v11: uint256 = (w2 >> 0) & M
            assert v11 < P, "canonical"
            w3: uint256 = convert(extract32(layers, unsafe_add(o, 112)), uint256)
            v12: uint256 = (w3 >> 192) & M
            assert v12 < P, "canonical"
            v13: uint256 = (w3 >> 128) & M
            assert v13 < P, "canonical"
            v14: uint256 = (w3 >> 64) & M
            assert v14 < P, "canonical"
            v15: uint256 = (w3 >> 0) & M
            assert v15 < P, "canonical"
            w4: uint256 = convert(extract32(layers, unsafe_add(o, 144)), uint256)
            v16: uint256 = (w4 >> 192) & M
            assert v16 < P, "canonical"
            v17: uint256 = (w4 >> 128) & M
            assert v17 < P, "canonical"
            v18: uint256 = (w4 >> 64) & M
            assert v18 < P, "canonical"
            v19: uint256 = (w4 >> 0) & M
            assert v19 < P, "canonical"
            w5: uint256 = convert(extract32(layers, unsafe_add(o, 176)), uint256)
            v20: uint256 = (w5 >> 192) & M
            assert v20 < P, "canonical"
            v21: uint256 = (w5 >> 128) & M
            assert v21 < P, "canonical"
            v22: uint256 = (w5 >> 64) & M
            assert v22 < P, "canonical"
            v23: uint256 = (w5 >> 0) & M
            assert v23 < P, "canonical"
            q0_ee0: uint256 = unsafe_add(v0, v12) % P
            q0_ee1: uint256 = unsafe_sub(unsafe_add(v0, P), v12) % P
            q0_eo0: uint256 = unsafe_add(v6, v18) % P
            q0_eo1: uint256 = unsafe_sub(unsafe_add(v6, P), v18) % P
            q0_e0: uint256 = unsafe_add(q0_ee0, q0_eo0) % P
            q0_e2: uint256 = unsafe_sub(unsafe_add(q0_ee0, P), q0_eo0) % P
            q0_e1: uint256 = unsafe_add(q0_ee1, (unsafe_mul(q0_eo1, 18446462594437873665) % P)) % P
            q0_e3: uint256 = unsafe_sub(unsafe_add(q0_ee1, P), (unsafe_mul(q0_eo1, 18446462594437873665) % P)) % P
            q0_oe0: uint256 = unsafe_add(v3, v15) % P
            q0_oe1: uint256 = unsafe_sub(unsafe_add(v3, P), v15) % P
            q0_oo0: uint256 = unsafe_add(v9, v21) % P
            q0_oo1: uint256 = unsafe_sub(unsafe_add(v9, P), v21) % P
            q0_o0: uint256 = unsafe_add(q0_oe0, q0_oo0) % P
            q0_o2: uint256 = unsafe_sub(unsafe_add(q0_oe0, P), q0_oo0) % P
            q0_o1: uint256 = unsafe_add(q0_oe1, (unsafe_mul(q0_oo1, 18446462594437873665) % P)) % P
            q0_o3: uint256 = unsafe_sub(unsafe_add(q0_oe1, P), (unsafe_mul(q0_oo1, 18446462594437873665) % P)) % P
            q0_0: uint256 = unsafe_add(q0_e0, q0_o0) % P
            q0_4: uint256 = unsafe_sub(unsafe_add(q0_e0, P), q0_o0) % P
            q0_1: uint256 = unsafe_add(q0_e1, (unsafe_mul(q0_o1, 1099511627520) % P)) % P
            q0_5: uint256 = unsafe_sub(unsafe_add(q0_e1, P), (unsafe_mul(q0_o1, 1099511627520) % P)) % P
            q0_2: uint256 = unsafe_add(q0_e2, (unsafe_mul(q0_o2, 18446462594437873665) % P)) % P
            q0_6: uint256 = unsafe_sub(unsafe_add(q0_e2, P), (unsafe_mul(q0_o2, 18446462594437873665) % P)) % P
            q0_3: uint256 = unsafe_add(q0_e3, (unsafe_mul(q0_o3, 16777216) % P)) % P
            q0_7: uint256 = unsafe_sub(unsafe_add(q0_e3, P), (unsafe_mul(q0_o3, 16777216) % P)) % P
            q1_ee0: uint256 = unsafe_add(v1, v13) % P
            q1_ee1: uint256 = unsafe_sub(unsafe_add(v1, P), v13) % P
            q1_eo0: uint256 = unsafe_add(v7, v19) % P
            q1_eo1: uint256 = unsafe_sub(unsafe_add(v7, P), v19) % P
            q1_e0: uint256 = unsafe_add(q1_ee0, q1_eo0) % P
            q1_e2: uint256 = unsafe_sub(unsafe_add(q1_ee0, P), q1_eo0) % P
            q1_e1: uint256 = unsafe_add(q1_ee1, (unsafe_mul(q1_eo1, 18446462594437873665) % P)) % P
            q1_e3: uint256 = unsafe_sub(unsafe_add(q1_ee1, P), (unsafe_mul(q1_eo1, 18446462594437873665) % P)) % P
            q1_oe0: uint256 = unsafe_add(v4, v16) % P
            q1_oe1: uint256 = unsafe_sub(unsafe_add(v4, P), v16) % P
            q1_oo0: uint256 = unsafe_add(v10, v22) % P
            q1_oo1: uint256 = unsafe_sub(unsafe_add(v10, P), v22) % P
            q1_o0: uint256 = unsafe_add(q1_oe0, q1_oo0) % P
            q1_o2: uint256 = unsafe_sub(unsafe_add(q1_oe0, P), q1_oo0) % P
            q1_o1: uint256 = unsafe_add(q1_oe1, (unsafe_mul(q1_oo1, 18446462594437873665) % P)) % P
            q1_o3: uint256 = unsafe_sub(unsafe_add(q1_oe1, P), (unsafe_mul(q1_oo1, 18446462594437873665) % P)) % P
            q1_0: uint256 = unsafe_add(q1_e0, q1_o0) % P
            q1_4: uint256 = unsafe_sub(unsafe_add(q1_e0, P), q1_o0) % P
            q1_1: uint256 = unsafe_add(q1_e1, (unsafe_mul(q1_o1, 1099511627520) % P)) % P
            q1_5: uint256 = unsafe_sub(unsafe_add(q1_e1, P), (unsafe_mul(q1_o1, 1099511627520) % P)) % P
            q1_2: uint256 = unsafe_add(q1_e2, (unsafe_mul(q1_o2, 18446462594437873665) % P)) % P
            q1_6: uint256 = unsafe_sub(unsafe_add(q1_e2, P), (unsafe_mul(q1_o2, 18446462594437873665) % P)) % P
            q1_3: uint256 = unsafe_add(q1_e3, (unsafe_mul(q1_o3, 16777216) % P)) % P
            q1_7: uint256 = unsafe_sub(unsafe_add(q1_e3, P), (unsafe_mul(q1_o3, 16777216) % P)) % P
            q2_ee0: uint256 = unsafe_add(v2, v14) % P
            q2_ee1: uint256 = unsafe_sub(unsafe_add(v2, P), v14) % P
            q2_eo0: uint256 = unsafe_add(v8, v20) % P
            q2_eo1: uint256 = unsafe_sub(unsafe_add(v8, P), v20) % P
            q2_e0: uint256 = unsafe_add(q2_ee0, q2_eo0) % P
            q2_e2: uint256 = unsafe_sub(unsafe_add(q2_ee0, P), q2_eo0) % P
            q2_e1: uint256 = unsafe_add(q2_ee1, (unsafe_mul(q2_eo1, 18446462594437873665) % P)) % P
            q2_e3: uint256 = unsafe_sub(unsafe_add(q2_ee1, P), (unsafe_mul(q2_eo1, 18446462594437873665) % P)) % P
            q2_oe0: uint256 = unsafe_add(v5, v17) % P
            q2_oe1: uint256 = unsafe_sub(unsafe_add(v5, P), v17) % P
            q2_oo0: uint256 = unsafe_add(v11, v23) % P
            q2_oo1: uint256 = unsafe_sub(unsafe_add(v11, P), v23) % P
            q2_o0: uint256 = unsafe_add(q2_oe0, q2_oo0) % P
            q2_o2: uint256 = unsafe_sub(unsafe_add(q2_oe0, P), q2_oo0) % P
            q2_o1: uint256 = unsafe_add(q2_oe1, (unsafe_mul(q2_oo1, 18446462594437873665) % P)) % P
            q2_o3: uint256 = unsafe_sub(unsafe_add(q2_oe1, P), (unsafe_mul(q2_oo1, 18446462594437873665) % P)) % P
            q2_0: uint256 = unsafe_add(q2_e0, q2_o0) % P
            q2_4: uint256 = unsafe_sub(unsafe_add(q2_e0, P), q2_o0) % P
            q2_1: uint256 = unsafe_add(q2_e1, (unsafe_mul(q2_o1, 1099511627520) % P)) % P
            q2_5: uint256 = unsafe_sub(unsafe_add(q2_e1, P), (unsafe_mul(q2_o1, 1099511627520) % P)) % P
            q2_2: uint256 = unsafe_add(q2_e2, (unsafe_mul(q2_o2, 18446462594437873665) % P)) % P
            q2_6: uint256 = unsafe_sub(unsafe_add(q2_e2, P), (unsafe_mul(q2_o2, 18446462594437873665) % P)) % P
            q2_3: uint256 = unsafe_add(q2_e3, (unsafe_mul(q2_o3, 16777216) % P)) % P
            q2_7: uint256 = unsafe_sub(unsafe_add(q2_e3, P), (unsafe_mul(q2_o3, 16777216) % P)) % P
            f0 = q0_7
            f1 = q1_7
            f2 = q2_7
            f0, f1, f2 = f3.mul3(f0, f1, f2, r0, r1, r2)
            f0 = unsafe_add(f0, q0_6) % P
            f1 = unsafe_add(f1, q1_6) % P
            f2 = unsafe_add(f2, q2_6) % P
            f0, f1, f2 = f3.mul3(f0, f1, f2, r0, r1, r2)
            f0 = unsafe_add(f0, q0_5) % P
            f1 = unsafe_add(f1, q1_5) % P
            f2 = unsafe_add(f2, q2_5) % P
            f0, f1, f2 = f3.mul3(f0, f1, f2, r0, r1, r2)
            f0 = unsafe_add(f0, q0_4) % P
            f1 = unsafe_add(f1, q1_4) % P
            f2 = unsafe_add(f2, q2_4) % P
            f0, f1, f2 = f3.mul3(f0, f1, f2, r0, r1, r2)
            f0 = unsafe_add(f0, q0_3) % P
            f1 = unsafe_add(f1, q1_3) % P
            f2 = unsafe_add(f2, q2_3) % P
            f0, f1, f2 = f3.mul3(f0, f1, f2, r0, r1, r2)
            f0 = unsafe_add(f0, q0_2) % P
            f1 = unsafe_add(f1, q1_2) % P
            f2 = unsafe_add(f2, q2_2) % P
            f0, f1, f2 = f3.mul3(f0, f1, f2, r0, r1, r2)
            f0 = unsafe_add(f0, q0_1) % P
            f1 = unsafe_add(f1, q1_1) % P
            f2 = unsafe_add(f2, q2_1) % P
            f0, f1, f2 = f3.mul3(f0, f1, f2, r0, r1, r2)
            f0 = unsafe_add(f0, q0_0) % P
            f1 = unsafe_add(f1, q1_0) % P
            f2 = unsafe_add(f2, q2_0) % P
            f0 = unsafe_mul(f0, 16140901060737761281) % P
            f1 = unsafe_mul(f1, 16140901060737761281) % P
            f2 = unsafe_mul(f2, 16140901060737761281) % P
            e0 = f0
            e1 = f1
            e2 = f2
        # The last layer, its coefficients at s_3 w9^i, by Horner.
        ey: uint256 = (p & 511) << 9
        y: uint256 = unsafe_mul(unsafe_mul(unsafe_mul(S3, tbl[ey & 63]) % P, tbl[unsafe_add(64, (ey >> 6) & 63)]) % P, tbl[unsafe_add(128, ey >> 12)]) % P
        h0: uint256 = l21
        h1: uint256 = l22
        h2: uint256 = l23
        h0 = unsafe_add(unsafe_mul(h0, y), l18) % P
        h1 = unsafe_add(unsafe_mul(h1, y), l19) % P
        h2 = unsafe_add(unsafe_mul(h2, y), l20) % P
        h0 = unsafe_add(unsafe_mul(h0, y), l15) % P
        h1 = unsafe_add(unsafe_mul(h1, y), l16) % P
        h2 = unsafe_add(unsafe_mul(h2, y), l17) % P
        h0 = unsafe_add(unsafe_mul(h0, y), l12) % P
        h1 = unsafe_add(unsafe_mul(h1, y), l13) % P
        h2 = unsafe_add(unsafe_mul(h2, y), l14) % P
        h0 = unsafe_add(unsafe_mul(h0, y), l9) % P
        h1 = unsafe_add(unsafe_mul(h1, y), l10) % P
        h2 = unsafe_add(unsafe_mul(h2, y), l11) % P
        h0 = unsafe_add(unsafe_mul(h0, y), l6) % P
        h1 = unsafe_add(unsafe_mul(h1, y), l7) % P
        h2 = unsafe_add(unsafe_mul(h2, y), l8) % P
        h0 = unsafe_add(unsafe_mul(h0, y), l3) % P
        h1 = unsafe_add(unsafe_mul(h1, y), l4) % P
        h2 = unsafe_add(unsafe_mul(h2, y), l5) % P
        h0 = unsafe_add(unsafe_mul(h0, y), l0) % P
        h1 = unsafe_add(unsafe_mul(h1, y), l1) % P
        h2 = unsafe_add(unsafe_mul(h2, y), l2) % P
        assert h0 == e0 and h1 == e1 and h2 == e2, "last"
    return True
