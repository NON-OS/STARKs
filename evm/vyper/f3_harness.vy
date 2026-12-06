# pragma version 0.4.3
# SPDX-License-Identifier: AGPL-3.0-or-later
# NONOS Operating System
"""
@title The field library behind external calls, for tests and gas
@notice Exposes f3.vy's F_p^3 operations as external functions, so
        evm/tests/test_vyper_f3.py can check them against the reference and
        measure their gas. Not part of any verifier.
"""

import f3


@external
@view
def mul(a: uint256[3], b: uint256[3]) -> uint256[3]:
    x: uint256 = 0
    y: uint256 = 0
    z: uint256 = 0
    x, y, z = f3.mul3(a[0], a[1], a[2], b[0], b[1], b[2])
    return [x, y, z]


@external
@view
def inv(a: uint256[3]) -> uint256[3]:
    x: uint256 = 0
    y: uint256 = 0
    z: uint256 = 0
    x, y, z = f3.inv3(a[0], a[1], a[2])
    return [x, y, z]


@external
@view
def add(a: uint256[3], b: uint256[3]) -> uint256[3]:
    x: uint256 = 0
    y: uint256 = 0
    z: uint256 = 0
    x, y, z = f3.add3(a[0], a[1], a[2], b[0], b[1], b[2])
    return [x, y, z]


@external
@view
def sub(a: uint256[3], b: uint256[3]) -> uint256[3]:
    x: uint256 = 0
    y: uint256 = 0
    z: uint256 = 0
    x, y, z = f3.sub3(a[0], a[1], a[2], b[0], b[1], b[2])
    return [x, y, z]
