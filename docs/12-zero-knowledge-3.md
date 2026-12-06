# 12. Zero-knowledge, part 3 of 3

Continued from [12-zero-knowledge-2.md](12-zero-knowledge-2.md).

### 4.4 FRI beyond layer zero (V5), continued

**The certificate.** `zk_rank` gives each mask column its own row, 304 in all, over the distinct
rows opened, so the check constrains each column and not only their sum. It refuses the collision
class, holds on every pinned proof, and runs in 16 to 20 s on one server core.

**Checked**, on the route 2 package, each proof with its own challenges and positions:

| proof | simulator rank, $\mathbb{F}_p$ | mask rank, $\mathbb{F}_p$ | H6: rank over $\mathbb{F}_{p^2}$ on $\ker A$ | fast certificate |
|---|---|---|---|---|
| withdraw-a | 1,328 | 1,328 | 664 of 740 | holds |
| withdraw-b | 1,328 | 1,328 | 664 of 740 | holds |
| honest | 1,328 | 1,328 | 664 of 740 | holds |
| spend | 1,328 | 1,328 | 664 of 740 | holds |
| control: masks of degree below $2^{12}$ | 1,328 | 318 | | fails, as it must |

- `zk_fri_rank`: both sides over $\mathbb{F}_p$.
- `zk_h6`: masks $N = W (x - z)(x - gz) R$, exactly $\ker A$.
- `zk_rank`: the certificate a wallet runs.

**Route 1, kept permanently.** The wallet runs `nox_prover::zk_fri_rank_check` on every proof and
re-proves with fresh entropy on a shortfall. A sent proof then satisfies (R) exactly. The
collision class sets how often that happens, about once in 2,044 proofs; Schwartz-Zippel adds
less than $2^{-101.6}$. `Shield.Launch` checks both figures in Lean. `Shield.Masking` extends
the Schwartz-Zippel bound to every query count up to 19: with all $12q + 512$ rows of $F$ the
failure stays below $2^{-100}$, so each point with fewer queries keeps it.

### 4.5 Digests and nonces (V6, V7)

- **Digests.** A Merkle digest is the random oracle on a leaf. Every unopened leaf holds values of
  blinded or masked polynomials at a point outside V1, and each has at least 64 bits of
  min-entropy given the whole view: Lemma 4.1 and Lemma 4.2 leave every such value undetermined.
  An observer who wants to test a guess at a leaf must query the oracle on it, and succeeds with
  probability at most $2^{-64}$ per query. So the digests can be replaced by uniform strings, at
  the cost $\varepsilon_{\mathrm{RO}}$ of the proposition.
- **Nonces.** They are the smallest winners against transcript states the simulator knows, and it
  computes them the same way.

### 4.6 The simulator

Given the public words:

1. Sample V1 and V2 uniformly.
2. Compute V3 and V4 from them (Section 4.3).
3. Sample $D^*$ as in Section 4.4 and compute V5 from it.
4. Commit random strings for every unopened leaf.
5. Program the random oracle so that each challenge, and each query position, is the one the
   simulated values assume.
6. Compute the nonces against the programmed states.

The hybrid argument then takes one step per section:
- 4.2 makes V1 and V2 uniform;
- 4.3 makes V3 and V4 the same functions of them;
- 4.4 makes V5 identical under (R);
- 4.5 replaces the digests at cost $\varepsilon_{\mathrm{RO}}$.

The blinding and mask polynomials are drawn from a pseudorandom function (Poseidon, keyed by a
seed from the operating system's CSPRNG: `air::zk::blinding_poly`, `seed_from_entropy`), not from
true randomness. So the statement is computational: it holds for any observer who cannot
distinguish that function from random.

### 4.7 Conditions and the code that meets each

| | condition | where | launch |
|---|---|---|---|
| Z1 | blinding degree covers what is opened: $d \ge E - 1$ | `air::zk::blinding_degree` | $164 \ge 155$ |
| Z2 | blinding fits under the composition bound: $D d + w - 1 < t$ | `air::zk::blinding_fits` | $1{,}805 < 8{,}192$ |
| Z3 | mask columns uniform of degree below $B$, read by no constraint | `hide_at`, `WiredMultiExt::with_mask`, `MASK_COLUMNS` = 2 | 2 columns |
| Z4 | the rank condition (R), over $\mathbb{F}_{p^2}$ with the mask pair opened as one value | `replay_pre::mask_pair_*`, `zk_rank`, `zk_fri_rank`, `zk_h6` | fails for about one proof in 2,044, which the wallet re-proves; checked on every proof sent |
| Z5 | fresh, secret seeds: 512 bytes from the CSPRNG per proof, never reused | `nox_prover::ENTROPY_BYTES`, `seed_from_entropy` | per proof |

Whether Z1 to Z5 match the conditions of Haböck's note item for item is for the auditor to
confirm against the note itself. They are this construction's own conditions, stated so that
each can be checked.

### 4.8 The relayed path

The settlement outer's witness is the inner proof and the public words, so whatever the outer
reveals is a function of the inner proof. Once the inner is zero-knowledge, the outer leaks
nothing beyond the public words and needs no mask of its own. It is blinded at degree 124
regardless.

### 4.9 A scan for secrets in the clear

The settled proof of transaction 0xbc0c2f0d (root c7701eaa) and the relayer's copy of its inner
proof were scanned for every secret of that spend: 198 words, each value, limb, blinding and key,
at every byte offset in both byte orders. There were no hits, and a control with one planted
secret was found. This rules out secrets in the clear. The sections above are what rule out
linear combinations.
