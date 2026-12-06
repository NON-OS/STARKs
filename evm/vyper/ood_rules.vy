# pragma version 0.4.3
# SPDX-License-Identifier: AGPL-3.0-or-later
# NONOS Operating System
"""
@title The composition at z, last part: the divisors
@notice H(z) from the transitions' batch, the row sets' sums the rules_part
        contracts leave, and the power of alpha after them.
"""

import f3
import transfer_rules
import transfer_div as D


@external
@view
def rest(z: uint256[3], tz: uint256[153], acc: uint256[3], sets: uint256[126], pw: uint256[3]) -> uint256[3]:
    return D.assemble(z, tz, acc, sets, pw)
