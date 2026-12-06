# pragma version 0.4.3
# SPDX-License-Identifier: AGPL-3.0-or-later
# NONOS Operating System
"""@title The composition at z, part one: the transition constraints."""

import f3
import transfer_rules
import transfer_step
import transfer_ood as O


@external
@view
def transitions(per: uint256[42], tz: uint256[153], tgz: uint256[153], alpha: uint256[3]) -> (uint256[3], uint256[3]):
    return O.transitions(per, tz, tgz, alpha)
