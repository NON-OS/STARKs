// SPDX-License-Identifier: AGPL-3.0-or-later
pragma solidity 0.8.28;

import {Field} from "src/Field.sol";

contract FieldHarness {
    function mul3(uint256[3] calldata a, uint256[3] calldata b) external pure returns (uint256[3] memory c) {
        (c[0], c[1], c[2]) = Field.mul3(a[0], a[1], a[2], b[0], b[1], b[2]);
    }

    function sub3(uint256[3] calldata a, uint256[3] calldata b) external pure returns (uint256[3] memory c) {
        (c[0], c[1], c[2]) = Field.sub3(a[0], a[1], a[2], b[0], b[1], b[2]);
    }

    function inv3(uint256[3] calldata a) external view returns (uint256[3] memory c) {
        (c[0], c[1], c[2]) = Field.inv3(a[0], a[1], a[2]);
    }
}
