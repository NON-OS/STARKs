# Deployed

Where the verifiers run, and what each one pins.


Sepolia test network. Every address below was read from the chain.

| contract | address |
|---|---|
| production pool (37-word transfers) | `0xaEe51E82965Ec1DeD870F3f4c248Ad4AdDc3e1cb` |
| its verifier | `0xDA9dD4A3e957AFD2179131273C93dabBA1186A44` |
| amount policy | `0x660f66ab31Ca9919D9e1770FEDc88Ff2dd29CE59` |
| fee router | `0x0Be77d3cF5Dd8989254e1f75B5D520f483603f6D` |
| association registry | `0xF6B5c3470eb7F1bdE3412E72Eff4235A4536a206` |
| root bounty | `0x0DBdEA16938d8c7efd54fBf5CEFE20EF31FA4cAd` |
| link registry | `0xf1DC54d83b21D416ce619fA8C2E29C8381594225` |
| NOX (test token) | `0x3E5249A65CA513D5e11260222e0D26f46b465d36` |
| test faucet | `0x871bc3AD5DA20c399d631817637cB5FB29eB04B4` |
| owner of the pool (Safe) | `0xD4251BA8bD4F68690BaB9f27d544819cFBE11854` |
| pool for 36-word transfers | `0xD0dBCe195c082DA39a218C62c01a732CE5b4d541` |

## What each verifier pins

| | transfer | transfer with not-before | claim | attestation | activity |
|---|---|---|---|---|---|
| image hash | `0x72f4ccfc…2765` | `0x4364151e…2429` | `0x2c417abf…5ee5` | `0x4a0c6d79…8d93` | `0x3dc8e36e…b12c` |
| program hash | `0xfbf04c7e…1677` | `0x5f9aa987…a965` | `0x86780401…eded` | `0xa74b431b…08c1` | `0xd9156056…60fd` |
| periodic root | `0x898b800f…2888` | the same | `0x572ce7aa…42b5` | `0xaeb47d73…55fb` | `0xbce7b94b…5d48` |

The full values, every accepted parameter identity and every pinned proof's keccak256 are in each
statement's `spec/<statement>/MANIFEST.md`. `nox_verify/src/statements.rs` holds the same values
and refuses a proof made under any other.
