// NONOS Operating System (AGPL-3.0-or-later)
//! The spends the wallet vectors are made from: an ETH transfer to a payee,
//! ETH withdrawals, and a NOX transfer, against one fixture pool. The
//! `not_before` build proves the 37-word statement at the production pool's
//! fees and standard sizes instead.

/// The zero address: no recipient.
const ZERO: &str = "0x0000000000000000000000000000000000000000";

/// The withdrawals' fixed recipient.
const RECIPIENT: &str = "0x8ba1f109551bd432803012645ac136ddd64dba72";

pub struct Case {
    pub name: &'static str,
    pub asset: u64,
    pub input: u64,
    pub public_amount: u64,
    pub fee: u64,
    pub outputs: [u64; 2],
    /// Output 0 to the payee's key, or both to the spender.
    pub to_payee: bool,
    pub recipient: &'static str,
    pub clearing_price: u64,
}

/// The four spends of the 36-word set.
#[cfg(not(feature = "not_before"))]
pub fn cases() -> [Case; 4] {
    [
        Case {
            name: "transfer-eth",
            asset: 0,
            input: 2_000_000_000_000_000,
            public_amount: 0,
            fee: 100_000_000_000_000,
            outputs: [2_000_000_000_000_000, 1_900_000_000_000_000],
            to_payee: true,
            recipient: ZERO,
            clearing_price: 0,
        },
        Case {
            name: "withdraw-eth",
            asset: 0,
            input: 2_000_000_000_000_000,
            public_amount: 2_000_000_000_000_000,
            fee: 100_000_000_000_000,
            outputs: [1_900_000_000_000_000, 0],
            to_payee: false,
            recipient: RECIPIENT,
            clearing_price: 1_000_000,
        },
        // Fee at 0.5% of the withdrawn amount, the most the pool takes on a
        // withdrawal, so the pool settles it end to end.
        Case {
            name: "withdraw-capped",
            asset: 0,
            input: 2_000_000_000_000_000,
            public_amount: 2_000_000_000_000_000,
            fee: 10_000_000_000_000,
            outputs: [1_990_000_000_000_000, 0],
            to_payee: false,
            recipient: RECIPIENT,
            clearing_price: 1_000_000,
        },
        Case {
            name: "transfer-nox",
            asset: 1,
            input: 5_000_000,
            public_amount: 0,
            fee: 100_000,
            outputs: [5_000_000, 4_900_000],
            to_payee: true,
            recipient: ZERO,
            clearing_price: 0,
        },
    ]
}

/*
 * The 37-word statement, at the fees the production pool's policy accepts
 * from a relayed proof: the protocol part (a flat fee for a transfer, 0.5%
 * of the amount for a withdrawal) plus the lowest gas rung. Public amounts
 * are standard sizes of each asset's range, ETH 10^16 to 10^19 wei and NOX
 * 10^12 to 10^15 units, so the pool takes every one of these as it stands.
 * Each was checked with the policy's `settlementFee(asset, amount, fee,
 * true)` before it was pinned.
 */
#[cfg(feature = "not_before")]
pub fn cases() -> [Case; 4] {
    [
        Case {
            name: "transfer-eth",
            asset: 0,
            input: 10_000_000_000_000_000,
            public_amount: 0,
            fee: 3_000_000_000_000_000,
            outputs: [10_000_000_000_000_000, 7_000_000_000_000_000],
            to_payee: true,
            recipient: ZERO,
            clearing_price: 0,
        },
        Case {
            name: "withdraw-eth",
            asset: 0,
            input: 10_000_000_000_000_000,
            public_amount: 10_000_000_000_000_000,
            fee: 2_550_000_000_000_000,
            outputs: [7_450_000_000_000_000, 0],
            to_payee: false,
            recipient: RECIPIENT,
            clearing_price: 1_000_000,
        },
        Case {
            name: "transfer-nox",
            asset: 1,
            input: 10_000_000_000_000,
            public_amount: 0,
            fee: 2_400_000_000_000,
            outputs: [10_000_000_000_000, 7_600_000_000_000],
            to_payee: true,
            recipient: ZERO,
            clearing_price: 0,
        },
        Case {
            name: "withdraw-nox",
            asset: 1,
            input: 10_000_000_000_000,
            public_amount: 10_000_000_000_000,
            fee: 2_050_000_000_000,
            outputs: [7_950_000_000_000, 0],
            to_payee: false,
            recipient: RECIPIENT,
            clearing_price: 1_000_000,
        },
    ]
}
