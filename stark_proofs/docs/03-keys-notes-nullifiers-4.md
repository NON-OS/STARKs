# 03. Keys, notes and nullifiers, part 4 of 4

Continued from [03-keys-notes-nullifiers-3.md](03-keys-notes-nullifiers-3.md).

## 9. Open items

- **Amount bound in the client.** The circuit proves values up to $p - 2$ (Corollary 4.4,
  [03-values.md](03-values.md)). A wallet's balance check refuses a
  sum above $2^{64} - 1$ but does not refuse a single output in $[p - 1, 2^{64})$. Such a note
  cannot be spent, and the prover refuses the payment that creates it, so the failure is a
  refused payment, not a loss of funds.
- **Amount bound at deposit.** A deposit whose net value exceeds $p - 2$ creates a commitment no
  proof can spend. The pool's bound is `Goldilocks.MAX_VALUE`, and it must be at most $p - 2$.
- **Per-asset conservation.** [Section 4.5](03-values.md) covers a single-asset transfer. A
  swap needs conservation per asset.
- **Hiding and unlinkability** rest on modelling Poseidon as a random permutation (Proposition
  3.4 and Section 5). The security margin of the permutation is in
  [02-poseidon.md](02-poseidon.md).
