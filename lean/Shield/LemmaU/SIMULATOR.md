# The T1 simulator, step by step, and what each step rests on

The honest-verifier simulator of `docs/04-zero-knowledge.md` section 4.3,
for the T1 set (q = 23 queries, |R| = 2q + 7 random trace rows), written out
so that every step names its status: machine checked in this directory, on
paper here, or assumed. Nothing below changes the claim of `docs/10-claims.md`
section 10.6 or its public wording.

## The four values

Over F_p a trace column is seen at

- the q opened rows, T(x_i) for x_i in L (q values in F_p);
- the q next rows through the composition, T(g x_i) (q values);
- T(z) and T(gz) in K = F_p^3, sent in the proof (3 + 3 values in F_p).

That is 2q + 6 values over F_p. The count of 2q + 2 before the fix took
T(z) and T(gz) as one value each, as if z and gz were in F_p. The four
values it missed are the two extension coordinates of T(z) and the two of
T(gz). A mask polynomial with F_p coefficients is fixed in F_p^3 at z only
by three of its F_p-linear forms, so each out-of-domain point costs three
random rows, not one (Lemma U with c = 2 cubic factors: |R| >= s + 3c).

At |R| = 2q + 7 >= 2q + 6 the four are covered: the residual "short by four
values" is the state before the fix, and the margin closes it with one row
to spare. The smallest margin that covers the view is 6; T1 takes 7. No
margin change is needed, so there is no byte or gas cost to state against
the pins.

## The steps

| step | statement | status |
|---|---|---|
| 1 | Trace view: for distinct x_1..x_s in L, z and gz off H and L with coprime minimal polynomials, g uniform of degree below |R|, the values of Z_(H\R) g at the x_i and modulo m_z, m_gz are uniform exactly when |R| >= s + 3c | machine checked: `lemma_u_values` (Values.lean); at T1 with its hypotheses discharged, `trace_masks_T1` (TraceT1.lean): onto exactly when the coefficients are at least s + 6, for z and gz outside F_p with different cubics and Z nonzero at every point |
| 2 | The bound tied to the set: s = 2q, c = 2, |R| = 2q + 7 at T1 | machine checked as a count in `stark8/tests/lemma_u.rs` (Rust test, not Lean); rank measured in `stark8/tests/zk_rank.rs`; the bound and the margin are `outOfDomain` and `margin` in Consts.lean, `bound_is` and `margin_covers`, bound to `zk::rows` by `t1lab/tests/lean_lemma_u.rs` |
| 3 | X^3 - 2 has no root in F_p, p = 2^64 - 2^32 + 1: 2^((p-1)/3) mod p = 2^32 - 1, not 1 | machine checked: `two_not_a_cube` (Cube.lean), the kernel computing `Shield.Field.powMod`, proved equal to b^e mod m |
| 4 | From 3: X^3 - 2 has no root in F_p and K = F_p[X]/(X^3 - 2) is a field; a z in K outside F_p has a cubic minimal polynomial, two distinct ones are coprime, and none has a root in F_p (so none meets an x_i) | machine checked: p prime (`p_prime`), F_p a field (`Fp`), no cube root of 2 (`two_no_cube`), K a field (`Fp3`); the cubic of z (`mz`) vanishes at z and has no root in F (`mz_root`, `mz_no_root`), 1, z, z^2 are a basis (`indep`, `span`), residues modulo it are values at z (`cong_iff_value`), units and coprime cubics (`unit_of_ne`, `coprime_of_ne`) |
| 5 | z and gz off H and L, so Z_(H\R) is a unit modulo m_z and m_gz, and the x_i are off H | code: `draw_z` redraws until z^n != 1 and (z/σ)^|L| != 1 (`stark8/src/stark/draw_z_tests.rs`); L is a coset disjoint from H; n = 2^`logN` and g = `gVal` of order 2^`logOrder` in Consts.lean, bound to `Domains::g` and `Params::fri` by `t1lab/tests/lean_lemma_u.rs` |
| 6 | Composition: each ρ_j has q + 1 coefficients in K; the q + 1 points (the x_i and z) are distinct, so ρ_j -> its values there is onto K^(q+1), and the chunk values are uniform but for the one sum per point the verifier checks | machine checked: `masks_onto` (Masks.lean), `lemma_u_values` over `ext3`, the field K from a non-cube; the non-cube at p is step 3 with item 5 |
| 7 | FRI: layer 0 is DEEP + G with G uniform of degree below n and independent of the witness, so layer 0 is a uniform polynomial of degree below n, and every later layer, the final polynomial and every opening are functions of it alone; G at the x_i is fixed by the public view | machine checked: 7a `mask_translate` and 7b `mask_eval` (FriMask.lean), over any field; 7c, every FRI message a function of layer 0 and the public challenges, is a statement about the code (section below) |
| 8 | Unopened leaves: each is H(s0, s1, row) with fresh uniform salts, so its digest is uniform and independent of the row | assumed: Keccak-256 as a random oracle |
| 9 | Fiat-Shamir: the simulator programs the oracle at the opened leaves and the transcript points | assumed: random oracle, as for soundness (`docs/03-soundness.md`) |
| 10 | The masks and salts are uniform: Keccak in counter mode over a seed from the caller entropy; the entropy and what is drawn from it are cleared after the proof | assumed: the entropy is uniform, or a PRF output under a secret key (`docs/04-zero-knowledge.md` section 4.4) |

## What is proved, what is assumed

Machine checked in Lean: step 1 (the trace masks, at T1 with every
hypothesis discharged: `trace_masks_T1`), step 3 (2 is not a cube modulo
p), step 4 (p prime, F_p and K fields, the cubic of a point of K and its
facts), step 6 (the composition masks at p: `masks_onto_T1`), step 7 (7a, 7b:
the FRI mask makes layer 0 a uniform polynomial and adds nothing at the
queries). Checked by test in Rust: step 2 (the count at T1), step 5 (z off
H and L). A statement about the code: 7c (FRI messages are functions of
layer 0 and the challenges). Assumed: steps 8 to 10 (random oracle,
uniform entropy). The
claim of section 10.6 holds as stated, statistical zero knowledge for an
honest verifier in the random oracle model; it is not a machine-checked
theorem end to end, and the public wording does not say it is.

Open: nothing in the algebra. What is not Lean is named: steps 2 and 5
(Rust tests), 7c (the code of `fri::prove_with`), and the assumptions 8 to
10.

## Closing the field steps

In order, one concern a commit; each lands with lake build green, no sorry,
and its theorems on propext and Quot.sound alone.

| item | content | lines | status |
|---|---|---|---|
| 4a | F[t]/(t^3 - a) as a commutative ring over any Fld (Ext3.lean) | 131 | proved |
| 4r | ring identities over any Fld by reflection: expand, sort, cancel (RingCheck.lean), the tool for 4b | 198 | proved |
| 4b | its inverse from a non-cube a: the product formula (Ext3Mul.lean), u adj(u) = N(u), N(u) = 0 only at u = 0, and `ext3 : Fld (E3 F)` (Ext3Inv.lean); no case on an equality in F | 291 | proved |
| 6 | step 6 by lemma_u_values at F = K: `masks_onto` (Masks.lean), any values at distinct points of K taken by a mask with as many coefficients | 37 | proved, given a non-cube in F |
| 1 | p prime by Pocklington with F = 2^32 and the witness 7: 2^32 divides r - 1 for each prime factor r (Fermat, a^gcd = 1, the halving lemma, gcd(p - 2, p) = 1), and a divisor of p strictly between 1 and p would have a prime factor at most 2^32 (Pocklington.lean, `p_prime`) | 191 | proved |
| 2 | Fermat for any prime r: primes and Euclid, C(r, k) and r | C(r, k) (Prime.lean), the binomial theorem, (x + 1)^r = x^r + 1, x^r = x and x^(r-1) = 1 mod r (Fermat.lean); done before item 1, which uses it for the prime factors of p | 177 | proved |
| 3 | `zmod q : Fld (Fin q)` for any prime q, the inverse x^(q-2) by Fermat (ZMod.lean) | 62 | proved |
| m | the minimal polynomial step: 1, z, z^2 independent (MinPoly.lean), evK (EvalK.lean), identities in K by reflection (E3Check.lean), the cubic of z (CubicZ.lean, CubicUnit.lean), step 1 at T1 (TraceT1.lean) | 561 | proved |
| 5 | the cube criterion: a root of X^3 - 2 in F_p gives 2^((p-1)/3) = 1 by Fermat, against `two_not_a_cube`: `two_no_cube`; then `Fp3` and `masks_onto_T1` (Close.lean) | 53 | proved |

## The pair z, g z

`trace_masks_T1` asks z and g z to have different cubics. They always do
(`Conj.lean`): the constant term of the cubic is -N, N(c z) = c^3 N(z),
and g = 7^((p-1)/2^11) has g^3 ≠ 1 (decided), so a shared cubic would give
c^3 = 1. In other words g z is never a Frobenius conjugate of z (that
would force N(g) = g^3 = 1). `trace_masks_T1_gz` is step 1 at T1 for the
pair the prover uses with that hypothesis gone. For z in F_p, which
`draw_z` does not refuse (one draw in about p^2), z and g z are two more
points of F_p and `trace_masks_T1_base` (Lemma U with no cubic) gives the
bound s + 2. The remaining hypotheses, distinct points and Z nonzero at
them, are step 5. No protocol change is needed.

## Step 7, stated before its proof

Where the code puts the mask: `deep::at` returns D(x) + G(x), where D is
the DEEP polynomial (the trace and chunk quotients by x - z and x - gz,
with γ, γ'' and δ) and G is the mask, n coefficients in K drawn by
`zk::Rng::poly3(n)` after the trace rows and the chunk masks, committed as
the last three base columns of the composition tree. Layer 0 of FRI is
D + G on L; every later layer, every opening and the final polynomial are
computed by `fri::prove_with` from layer 0 and the transcript challenges
alone.

The randomness: G uniform on K^n (its n coefficients), independent of the
trace masks and the chunk masks; this is assumption 10 (a uniform stream),
nothing more. The masks: none but G; the trace and chunk masks are steps 1
and 6. For an honest prover D has fewer than n coefficients.

The lemma, in three parts:

- (7a) `mask_translate`: for any field K, any n and any D with at most n
  coefficients, G -> D + G is a bijection of the lists of n coefficients
  onto themselves, with inverse G' -> G' - D. So for G uniform, D + G is
  uniform on K^n whatever D is, and its law does not depend on the
  witness.
- (7b) `mask_eval`: at every point x, (D + G)(x) = D(x) + G(x). So the
  values of G the composition tree opens at the queries are layer 0 there
  less D there, and D there is fixed by the other opened values and the
  claims at z and gz: they add nothing to the view.
- (7c) on paper, by reading `fri::prove_with`: every FRI message is a
  function of layer 0 and the public challenges. With (7a), the FRI part of
  the view is a function of a uniform polynomial of n coefficients that is
  independent of the witness and of the rest of the view.

Three checks on the statement:

- The degree bound. FRI tests degree below |L| ρ = 2^(log_l - log_blowup)
  = 2^log_rows = n (`Params::fri`, stark8/src/stark/mod.rs:76-86: log_n =
  log_l, rate_bits = log_blowup); at T1, n = 2^11, |L| = 2^18, ρ = 2^-7.
  D: each trace column has n coefficients (n rows, inverse NTT) and each
  chunk n (`masked_chunks`, s + reveal = n), so every quotient by x - z or
  x - gz has at most n - 1, and deg D ≤ n - 2 < n. G: n coefficients
  (prove.rs:71, `rng.poly3(d.n())`). D + G has at most n coefficients.
- G out of domain: never evaluated at z or gz. The chunk values at z are
  computed from the chunks alone (prove.rs:82, `chunks.iter().map(|c|
  eval3(c, z))`; the mask is a separate list appended to the columns at
  prove.rs:73), and `deep::at` splits the mask columns off before using
  `comp_z` (deep.rs:71 and deep.rs:117, `coords.split_at(coords.len() - 1)`).
  So 7a needs no conditioning on G(z) or G(gz).
- Openings and salts: 7b covers every query opening (the composition row at
  a query carries G there). The G columns are columns of the composition
  tree, committed with salts like every other column (prove.rs:75,
  `rows::commit(.., &salts, COMP)`), so its unopened leaves are step 8.

- 7c, read off the code. The stark prover calls FRI once, with layer 0,
  the fixed shift, the parameters, the transcript and the salts
  (stark/prove.rs:99); `fri::prove_with` (fri/prove.rs:46-51) takes
  nothing else, so no witness value reaches it except through layer 0.
  Its messages: each root (fri/prove.rs:75) is a hash of salted leaves of
  the current layer; each nonce (77, 95) and each β (78) and query index
  (96) is drawn from the transcript after those roots; the last layer
  (92-94) is the interpolation of the final fold; each opening (109-111)
  is a salt, eight layer values and a path. Every fold is a function of
  the layer before and β. So the FRI part of the view is a function of
  layer 0, the transcript and the salts, and the salts are step 8.

7a and 7b are the Lean; 7c stays a statement about the code.
