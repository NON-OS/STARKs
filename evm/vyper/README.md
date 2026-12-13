# evm/vyper

The T1 transfer verifier in Vyper 0.4.3. `t1_verifier.vy` holds the addresses of its seventeen parts
as public immutables and no state, and calls them in transcript order:

| part | check |
|---|---|
| `t1_replay.vy` | the transcript: statement, words, roots, claims, grinds; every challenge |
| `t1_merkle.vy` | the multiproofs of the four trees, one queue a tree |
| `t1_rows.vy`, `t1_deep.vy` | the opened rows against the gammas; the DEEP value per query |
| `t1_fri.vy`, `t1_last.vy` | the radix-8 folds; the last layer at the point of each query |
| `periodic_at.vy`, `p2_lane0.vy`, `p2_lane1.vy`, `transitions.vy` | the transitions at z |
| `rules_part1.vy` to `rules_part4.vy` | the 245 row rules at z |
| `divisors_inv1.vy`, `divisors_inv2.vy`, `divisors.vy` | the divisors and H(z) |

Shared code: `f3.vy` (F_p^3), `t1_consts.vy` and `t1_sort.vy` (generated). Every part is within the
24,576-byte limit; `tests/test_no_privilege.py` scans each for storage writes, caller checks and
non-static calls.
