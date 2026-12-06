# pragma version 0.4.3
# SPDX-License-Identifier: AGPL-3.0-or-later
# NONOS Operating System
"""@title The composition at z, part one: the transition constraints."""

import f3
import transfer_rules
import transfer_step
import transfer_periodic
import transfer_vm
import transfer_div
import transfer_ood as O


@external
@view
def transitions(z: uint256[3], tz: uint256[153], tgz: uint256[153], alpha: uint256[3]) -> (uint256[3], uint256[3]):
    return O.transitions(z, tz, tgz, alpha)
