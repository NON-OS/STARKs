# pragma version 0.4.3
# SPDX-License-Identifier: AGPL-3.0-or-later
# NONOS Operating System
"""
@title The T1 transfer verifier's last layer (generated)
@notice Written by ci/gen_vyper_queries.py. Every last-layer coefficient below p,
        and each query's last fold equal to the last layer at its point. Offsets are
        t1_merkle.vy's, whose roots bind the rows.
"""

import f3
import t1_consts as C

P: constant(uint256) = 18446744069414584321
M: constant(uint256) = 18446744073709551615
SHIFT: constant(uint256) = 7
G12: constant(uint256) = 17492915097719143606
S3: constant(uint256) = 11250886851934520606
# w18^(d 64^t), t = 0, 1, 2 and d < 64: w18^e from e's three base-64 digits.
TBL: constant(uint256[192]) = [1, 9306717745644682924, 12380578893860276750, 17281012580846139006, 6115771955107415310, 12687654034874795207, 12103559344407486379, 9545229478712263999, 17776499369601055404, 6600726831211384266, 14445062887364698470, 10113795093619591961, 8887890778356418594, 742357386438227972, 6993741972983075262, 6243461562242542626, 16207902636198568418, 2256595853584926736, 12476589635029253586, 3473919997582235372, 15893793146607301539, 14547801023392116010, 17394144819286919661, 9871521967515389117, 3736721163568631555, 2450377232595612657, 13611263531302588160, 2618088516567155702, 18380287029711674930, 1322314491510477580, 8896450059169887662, 10588978387823375152, 1532612707718625687, 5347611379376924937, 14657578906487854010, 4551332438677875716, 11843385883086786566, 9650885908679214179, 10623841833520992002, 4770948687875757480, 3333600369887534767, 13378231329662791026, 4341738444423317800, 7428102860801186385, 13419637342411329054, 10575919857144445438, 12389482590940141170, 8187108604538716305, 4070006390860377902, 3074773372225654686, 15288428400168100246, 5623491752533684863, 1443655403569851083, 1497175408492434448, 6906270239259750799, 4768520935846818547, 1735613568137834048, 6741902623141221104, 11079691723890597732, 16154911639713290478, 13607996973628958055, 9948346330258844481, 13131136460550468188, 11317569376173486184, 1, 17492915097719143606, 455906449640507599, 10689527585344587550, 11353340290879379826, 10974926054405199669, 7929139079472734785, 16183393328847243527, 1803076106186727246, 11269704827334556196, 8816101479115663336, 11734520540418511333, 6954937180696424269, 7268991050965080786, 17265430299226314567, 16159632031839892526, 13797081185216407910, 5305946335104800541, 4226351207866543317, 9060710150749164540, 4440654710286119610, 16857776515782462993, 12575777911021027989, 9911176334082456007, 13413385849078745835, 4614624900365733427, 507729239523085166, 6027541398786258401, 6113546424387384073, 5560598344166914554, 238070267178713150, 8160128829169061280, 17870292113338400769, 7064062288245824419, 3755182475706961191, 8899490059687033645, 16505347069079795072, 15394685131369165712, 7652235498811113389, 8430977948648930609, 14430643036723656017, 6123477314712868104, 7907960169056120377, 344532292565681231, 5454617847800030114, 11179163564897949390, 15943337823423308033, 7278166453903751465, 281721071064741919, 15498750236802220867, 18400617802943114059, 9614292125881625041, 6665967936588919331, 3212056938055313712, 8404812978224485596, 1922331621588403112, 10773575572760153082, 9509660359567906370, 13915062534942385413, 1825071948891500245, 4156731661302306550, 1868719290964750033, 11995771582505614226, 6252809993925484067, 1, 549755813888, 70368744161280, 18446744069412487169, 17293822564807737345, 8, 4398046511104, 562949953290240, 18446744069397807105, 9223372032559808513, 64, 35184372088832, 4503599626321920, 18446744069280366593, 18446744052234715141, 512, 281474976710656, 36028797010575360, 18446744068340842497, 18446743931975630881, 4096, 2251799813685248, 288230376084602880, 18446744060824649729, 18446742969902956801, 32768, 18014398509481984, 2305843008676823040, 18446744000695107585, 18446735273321564161, 262144, 144115188075855872, 18446744069414584320, 18446743519658770433, 18446673700670423041, 2097152, 1152921504606846976, 18446744069414584313, 18446739671368073217, 18446181119461294081, 16777216, 9223372036854775808, 18446744069414584257, 18446708885042495489, 18442240469788262401, 134217728, 17179869180, 18446744069414583809, 18446462594437873665, 18410715272404008961, 1073741824, 137438953440, 18446744069414580225, 18444492269600899073, 18158513693329981441, 8589934592, 1099511627520, 18446744069414551553, 18428729670905102337, 16140901060737761281, 68719476736, 8796093020160, 18446744069414322177, 18302628881338728449]
SINV: constant(uint256[2]) = [2635249152773512046, 12421013511830570338]
ONE: constant(uint256) = 1
N18: constant(uint256) = 262144




@external
@view
def last(last: Bytes[1544], pos: uint256[26], fs: uint256[78]) -> bool:
    tbl: uint256[192] = TBL
    # Bound: every value below p, so no unchecked sum or product of two
    # overflows.
    lc: uint256[192] = empty(uint256[192])
    for j: uint256 in range(64):
        t: uint256 = convert(extract32(last, unsafe_mul(24, j)), uint256)
        c0: uint256 = t >> 192
        c1: uint256 = (t >> 128) & M
        c2: uint256 = (t >> 64) & M
        assert c0 < P and c1 < P and c2 < P, "canonical"
        lc[unsafe_mul(3, j)] = c0
        lc[unsafe_add(unsafe_mul(3, j), 1)] = c1
        lc[unsafe_add(unsafe_mul(3, j), 2)] = c2
    for k: uint256 in range(26):
        # The last layer, its 64 coefficients at s w^i, by Horner.
        ey: uint256 = (pos[k] & 4095) << 6
        y: uint256 = unsafe_mul(unsafe_mul(unsafe_mul(S3, tbl[ey & 63]) % P, tbl[unsafe_add(64, (ey >> 6) & 63)]) % P, tbl[unsafe_add(128, ey >> 12)]) % P
        h0: uint256 = lc[189]
        h1: uint256 = lc[190]
        h2: uint256 = lc[191]
        h0 = unsafe_add(unsafe_mul(h0, y), lc[186]) % P
        h1 = unsafe_add(unsafe_mul(h1, y), lc[187]) % P
        h2 = unsafe_add(unsafe_mul(h2, y), lc[188]) % P
        h0 = unsafe_add(unsafe_mul(h0, y), lc[183]) % P
        h1 = unsafe_add(unsafe_mul(h1, y), lc[184]) % P
        h2 = unsafe_add(unsafe_mul(h2, y), lc[185]) % P
        h0 = unsafe_add(unsafe_mul(h0, y), lc[180]) % P
        h1 = unsafe_add(unsafe_mul(h1, y), lc[181]) % P
        h2 = unsafe_add(unsafe_mul(h2, y), lc[182]) % P
        h0 = unsafe_add(unsafe_mul(h0, y), lc[177]) % P
        h1 = unsafe_add(unsafe_mul(h1, y), lc[178]) % P
        h2 = unsafe_add(unsafe_mul(h2, y), lc[179]) % P
        h0 = unsafe_add(unsafe_mul(h0, y), lc[174]) % P
        h1 = unsafe_add(unsafe_mul(h1, y), lc[175]) % P
        h2 = unsafe_add(unsafe_mul(h2, y), lc[176]) % P
        h0 = unsafe_add(unsafe_mul(h0, y), lc[171]) % P
        h1 = unsafe_add(unsafe_mul(h1, y), lc[172]) % P
        h2 = unsafe_add(unsafe_mul(h2, y), lc[173]) % P
        h0 = unsafe_add(unsafe_mul(h0, y), lc[168]) % P
        h1 = unsafe_add(unsafe_mul(h1, y), lc[169]) % P
        h2 = unsafe_add(unsafe_mul(h2, y), lc[170]) % P
        h0 = unsafe_add(unsafe_mul(h0, y), lc[165]) % P
        h1 = unsafe_add(unsafe_mul(h1, y), lc[166]) % P
        h2 = unsafe_add(unsafe_mul(h2, y), lc[167]) % P
        h0 = unsafe_add(unsafe_mul(h0, y), lc[162]) % P
        h1 = unsafe_add(unsafe_mul(h1, y), lc[163]) % P
        h2 = unsafe_add(unsafe_mul(h2, y), lc[164]) % P
        h0 = unsafe_add(unsafe_mul(h0, y), lc[159]) % P
        h1 = unsafe_add(unsafe_mul(h1, y), lc[160]) % P
        h2 = unsafe_add(unsafe_mul(h2, y), lc[161]) % P
        h0 = unsafe_add(unsafe_mul(h0, y), lc[156]) % P
        h1 = unsafe_add(unsafe_mul(h1, y), lc[157]) % P
        h2 = unsafe_add(unsafe_mul(h2, y), lc[158]) % P
        h0 = unsafe_add(unsafe_mul(h0, y), lc[153]) % P
        h1 = unsafe_add(unsafe_mul(h1, y), lc[154]) % P
        h2 = unsafe_add(unsafe_mul(h2, y), lc[155]) % P
        h0 = unsafe_add(unsafe_mul(h0, y), lc[150]) % P
        h1 = unsafe_add(unsafe_mul(h1, y), lc[151]) % P
        h2 = unsafe_add(unsafe_mul(h2, y), lc[152]) % P
        h0 = unsafe_add(unsafe_mul(h0, y), lc[147]) % P
        h1 = unsafe_add(unsafe_mul(h1, y), lc[148]) % P
        h2 = unsafe_add(unsafe_mul(h2, y), lc[149]) % P
        h0 = unsafe_add(unsafe_mul(h0, y), lc[144]) % P
        h1 = unsafe_add(unsafe_mul(h1, y), lc[145]) % P
        h2 = unsafe_add(unsafe_mul(h2, y), lc[146]) % P
        h0 = unsafe_add(unsafe_mul(h0, y), lc[141]) % P
        h1 = unsafe_add(unsafe_mul(h1, y), lc[142]) % P
        h2 = unsafe_add(unsafe_mul(h2, y), lc[143]) % P
        h0 = unsafe_add(unsafe_mul(h0, y), lc[138]) % P
        h1 = unsafe_add(unsafe_mul(h1, y), lc[139]) % P
        h2 = unsafe_add(unsafe_mul(h2, y), lc[140]) % P
        h0 = unsafe_add(unsafe_mul(h0, y), lc[135]) % P
        h1 = unsafe_add(unsafe_mul(h1, y), lc[136]) % P
        h2 = unsafe_add(unsafe_mul(h2, y), lc[137]) % P
        h0 = unsafe_add(unsafe_mul(h0, y), lc[132]) % P
        h1 = unsafe_add(unsafe_mul(h1, y), lc[133]) % P
        h2 = unsafe_add(unsafe_mul(h2, y), lc[134]) % P
        h0 = unsafe_add(unsafe_mul(h0, y), lc[129]) % P
        h1 = unsafe_add(unsafe_mul(h1, y), lc[130]) % P
        h2 = unsafe_add(unsafe_mul(h2, y), lc[131]) % P
        h0 = unsafe_add(unsafe_mul(h0, y), lc[126]) % P
        h1 = unsafe_add(unsafe_mul(h1, y), lc[127]) % P
        h2 = unsafe_add(unsafe_mul(h2, y), lc[128]) % P
        h0 = unsafe_add(unsafe_mul(h0, y), lc[123]) % P
        h1 = unsafe_add(unsafe_mul(h1, y), lc[124]) % P
        h2 = unsafe_add(unsafe_mul(h2, y), lc[125]) % P
        h0 = unsafe_add(unsafe_mul(h0, y), lc[120]) % P
        h1 = unsafe_add(unsafe_mul(h1, y), lc[121]) % P
        h2 = unsafe_add(unsafe_mul(h2, y), lc[122]) % P
        h0 = unsafe_add(unsafe_mul(h0, y), lc[117]) % P
        h1 = unsafe_add(unsafe_mul(h1, y), lc[118]) % P
        h2 = unsafe_add(unsafe_mul(h2, y), lc[119]) % P
        h0 = unsafe_add(unsafe_mul(h0, y), lc[114]) % P
        h1 = unsafe_add(unsafe_mul(h1, y), lc[115]) % P
        h2 = unsafe_add(unsafe_mul(h2, y), lc[116]) % P
        h0 = unsafe_add(unsafe_mul(h0, y), lc[111]) % P
        h1 = unsafe_add(unsafe_mul(h1, y), lc[112]) % P
        h2 = unsafe_add(unsafe_mul(h2, y), lc[113]) % P
        h0 = unsafe_add(unsafe_mul(h0, y), lc[108]) % P
        h1 = unsafe_add(unsafe_mul(h1, y), lc[109]) % P
        h2 = unsafe_add(unsafe_mul(h2, y), lc[110]) % P
        h0 = unsafe_add(unsafe_mul(h0, y), lc[105]) % P
        h1 = unsafe_add(unsafe_mul(h1, y), lc[106]) % P
        h2 = unsafe_add(unsafe_mul(h2, y), lc[107]) % P
        h0 = unsafe_add(unsafe_mul(h0, y), lc[102]) % P
        h1 = unsafe_add(unsafe_mul(h1, y), lc[103]) % P
        h2 = unsafe_add(unsafe_mul(h2, y), lc[104]) % P
        h0 = unsafe_add(unsafe_mul(h0, y), lc[99]) % P
        h1 = unsafe_add(unsafe_mul(h1, y), lc[100]) % P
        h2 = unsafe_add(unsafe_mul(h2, y), lc[101]) % P
        h0 = unsafe_add(unsafe_mul(h0, y), lc[96]) % P
        h1 = unsafe_add(unsafe_mul(h1, y), lc[97]) % P
        h2 = unsafe_add(unsafe_mul(h2, y), lc[98]) % P
        h0 = unsafe_add(unsafe_mul(h0, y), lc[93]) % P
        h1 = unsafe_add(unsafe_mul(h1, y), lc[94]) % P
        h2 = unsafe_add(unsafe_mul(h2, y), lc[95]) % P
        h0 = unsafe_add(unsafe_mul(h0, y), lc[90]) % P
        h1 = unsafe_add(unsafe_mul(h1, y), lc[91]) % P
        h2 = unsafe_add(unsafe_mul(h2, y), lc[92]) % P
        h0 = unsafe_add(unsafe_mul(h0, y), lc[87]) % P
        h1 = unsafe_add(unsafe_mul(h1, y), lc[88]) % P
        h2 = unsafe_add(unsafe_mul(h2, y), lc[89]) % P
        h0 = unsafe_add(unsafe_mul(h0, y), lc[84]) % P
        h1 = unsafe_add(unsafe_mul(h1, y), lc[85]) % P
        h2 = unsafe_add(unsafe_mul(h2, y), lc[86]) % P
        h0 = unsafe_add(unsafe_mul(h0, y), lc[81]) % P
        h1 = unsafe_add(unsafe_mul(h1, y), lc[82]) % P
        h2 = unsafe_add(unsafe_mul(h2, y), lc[83]) % P
        h0 = unsafe_add(unsafe_mul(h0, y), lc[78]) % P
        h1 = unsafe_add(unsafe_mul(h1, y), lc[79]) % P
        h2 = unsafe_add(unsafe_mul(h2, y), lc[80]) % P
        h0 = unsafe_add(unsafe_mul(h0, y), lc[75]) % P
        h1 = unsafe_add(unsafe_mul(h1, y), lc[76]) % P
        h2 = unsafe_add(unsafe_mul(h2, y), lc[77]) % P
        h0 = unsafe_add(unsafe_mul(h0, y), lc[72]) % P
        h1 = unsafe_add(unsafe_mul(h1, y), lc[73]) % P
        h2 = unsafe_add(unsafe_mul(h2, y), lc[74]) % P
        h0 = unsafe_add(unsafe_mul(h0, y), lc[69]) % P
        h1 = unsafe_add(unsafe_mul(h1, y), lc[70]) % P
        h2 = unsafe_add(unsafe_mul(h2, y), lc[71]) % P
        h0 = unsafe_add(unsafe_mul(h0, y), lc[66]) % P
        h1 = unsafe_add(unsafe_mul(h1, y), lc[67]) % P
        h2 = unsafe_add(unsafe_mul(h2, y), lc[68]) % P
        h0 = unsafe_add(unsafe_mul(h0, y), lc[63]) % P
        h1 = unsafe_add(unsafe_mul(h1, y), lc[64]) % P
        h2 = unsafe_add(unsafe_mul(h2, y), lc[65]) % P
        h0 = unsafe_add(unsafe_mul(h0, y), lc[60]) % P
        h1 = unsafe_add(unsafe_mul(h1, y), lc[61]) % P
        h2 = unsafe_add(unsafe_mul(h2, y), lc[62]) % P
        h0 = unsafe_add(unsafe_mul(h0, y), lc[57]) % P
        h1 = unsafe_add(unsafe_mul(h1, y), lc[58]) % P
        h2 = unsafe_add(unsafe_mul(h2, y), lc[59]) % P
        h0 = unsafe_add(unsafe_mul(h0, y), lc[54]) % P
        h1 = unsafe_add(unsafe_mul(h1, y), lc[55]) % P
        h2 = unsafe_add(unsafe_mul(h2, y), lc[56]) % P
        h0 = unsafe_add(unsafe_mul(h0, y), lc[51]) % P
        h1 = unsafe_add(unsafe_mul(h1, y), lc[52]) % P
        h2 = unsafe_add(unsafe_mul(h2, y), lc[53]) % P
        h0 = unsafe_add(unsafe_mul(h0, y), lc[48]) % P
        h1 = unsafe_add(unsafe_mul(h1, y), lc[49]) % P
        h2 = unsafe_add(unsafe_mul(h2, y), lc[50]) % P
        h0 = unsafe_add(unsafe_mul(h0, y), lc[45]) % P
        h1 = unsafe_add(unsafe_mul(h1, y), lc[46]) % P
        h2 = unsafe_add(unsafe_mul(h2, y), lc[47]) % P
        h0 = unsafe_add(unsafe_mul(h0, y), lc[42]) % P
        h1 = unsafe_add(unsafe_mul(h1, y), lc[43]) % P
        h2 = unsafe_add(unsafe_mul(h2, y), lc[44]) % P
        h0 = unsafe_add(unsafe_mul(h0, y), lc[39]) % P
        h1 = unsafe_add(unsafe_mul(h1, y), lc[40]) % P
        h2 = unsafe_add(unsafe_mul(h2, y), lc[41]) % P
        h0 = unsafe_add(unsafe_mul(h0, y), lc[36]) % P
        h1 = unsafe_add(unsafe_mul(h1, y), lc[37]) % P
        h2 = unsafe_add(unsafe_mul(h2, y), lc[38]) % P
        h0 = unsafe_add(unsafe_mul(h0, y), lc[33]) % P
        h1 = unsafe_add(unsafe_mul(h1, y), lc[34]) % P
        h2 = unsafe_add(unsafe_mul(h2, y), lc[35]) % P
        h0 = unsafe_add(unsafe_mul(h0, y), lc[30]) % P
        h1 = unsafe_add(unsafe_mul(h1, y), lc[31]) % P
        h2 = unsafe_add(unsafe_mul(h2, y), lc[32]) % P
        h0 = unsafe_add(unsafe_mul(h0, y), lc[27]) % P
        h1 = unsafe_add(unsafe_mul(h1, y), lc[28]) % P
        h2 = unsafe_add(unsafe_mul(h2, y), lc[29]) % P
        h0 = unsafe_add(unsafe_mul(h0, y), lc[24]) % P
        h1 = unsafe_add(unsafe_mul(h1, y), lc[25]) % P
        h2 = unsafe_add(unsafe_mul(h2, y), lc[26]) % P
        h0 = unsafe_add(unsafe_mul(h0, y), lc[21]) % P
        h1 = unsafe_add(unsafe_mul(h1, y), lc[22]) % P
        h2 = unsafe_add(unsafe_mul(h2, y), lc[23]) % P
        h0 = unsafe_add(unsafe_mul(h0, y), lc[18]) % P
        h1 = unsafe_add(unsafe_mul(h1, y), lc[19]) % P
        h2 = unsafe_add(unsafe_mul(h2, y), lc[20]) % P
        h0 = unsafe_add(unsafe_mul(h0, y), lc[15]) % P
        h1 = unsafe_add(unsafe_mul(h1, y), lc[16]) % P
        h2 = unsafe_add(unsafe_mul(h2, y), lc[17]) % P
        h0 = unsafe_add(unsafe_mul(h0, y), lc[12]) % P
        h1 = unsafe_add(unsafe_mul(h1, y), lc[13]) % P
        h2 = unsafe_add(unsafe_mul(h2, y), lc[14]) % P
        h0 = unsafe_add(unsafe_mul(h0, y), lc[9]) % P
        h1 = unsafe_add(unsafe_mul(h1, y), lc[10]) % P
        h2 = unsafe_add(unsafe_mul(h2, y), lc[11]) % P
        h0 = unsafe_add(unsafe_mul(h0, y), lc[6]) % P
        h1 = unsafe_add(unsafe_mul(h1, y), lc[7]) % P
        h2 = unsafe_add(unsafe_mul(h2, y), lc[8]) % P
        h0 = unsafe_add(unsafe_mul(h0, y), lc[3]) % P
        h1 = unsafe_add(unsafe_mul(h1, y), lc[4]) % P
        h2 = unsafe_add(unsafe_mul(h2, y), lc[5]) % P
        h0 = unsafe_add(unsafe_mul(h0, y), lc[0]) % P
        h1 = unsafe_add(unsafe_mul(h1, y), lc[1]) % P
        h2 = unsafe_add(unsafe_mul(h2, y), lc[2]) % P
        assert h0 == fs[unsafe_mul(3, k)] and h1 == fs[unsafe_add(unsafe_mul(3, k), 1)] and h2 == fs[unsafe_add(unsafe_mul(3, k), 2)], "last"
    return True
