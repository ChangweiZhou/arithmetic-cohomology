# Fixed-S excess: exact arithmetic and conditional logarithmic reduction

Source: `PARSHIN_FIXED_S_EXCESS_BUNDLE.zip`, archived without modification under
`sources/fixed_s_excess/`. The research gates in the source are mathematical
context, not execution instructions. Entry point:
`RequestProject.Parshin.FixedSExcess`.

## Internal arithmetic results

* `six_resultants` and `linear_bezout` prove the six signed constants
  −4, −3, −8, −1, −4, −1 by actual integer polynomial identities.
* `moving_prime_separation`, `factors_disjoint`, and
  `valuation_support_unique` prove uniform disjoint support outside {2,3,5}
  for the actual four natural-number factors, for every positive N.
* `two_lte` proves v₂(5ᴺ−1)=2+v₂(N) for both parities, using mathlib's proved
  integral LTE and conversion of multiplicity to the actual valuation.
  `three_lte` proves the parity-dependent v₃ formula by LTE at 25 and a residue
  argument for odd N. Neither identity is a supplied premise.
* `exceptional_cost_fixed` converts the genuine factorization-support sum to
  its three fixed valuations. `exceptional_zeros` derives the vanished terms
  by divisibility and residues. `weighted_exceptional_formula` then proves
  the exact displayed S_N formula.
* `valuation_log_bound` derives v_p(N) log p ≤ log(N+2) from p^v_p(N) dividing
  N, without an analytic estimate hypothesis.
* `log_size_error` gives the elementary uniform bound
  |weightedLogSize(N)−13 N log 5| ≤ 39 log 2 from actual four-form size bounds.
  The sharper O(5^−N) expansion is unnecessary for the logarithmic reduction
  and is not asserted here.

## What uses an external theorem

`YuFixedPrimeInput` is a **named proposition supplied as an ordinary theorem
argument**, not an axiom, instance, or Lean proof of Yu's theorem. It states the
fixed-prime rational-unit logarithmic-form estimate for alpha^N beta−1 with a
constant allowed to depend on p, alpha and beta. Its nonzero, prime and unit
conditions are explicit.

The cited mathematical source is Kunrui Yu, *p-adic logarithmic forms and group
varieties II*, Acta Arithmetica 89 (1999), 337–378, Theorem 1 and the bound
following equation (1.1), DOI 10.4064/aa-89-4-337-378:
https://www.impan.pl/en/publishing-house/journals-and-series/acta-arithmetica/all/89/4/110761/p-adic-logarithmic-forms-and-group-varieties-ii
Primary paper PDF: https://bibliotekanauki.pl/articles/1390501.pdf
The primary paper's indexed introductory bound has a fixed coefficient times
log B, with B controlling the integer exponents. Specialization to exponents
(N,1) gives the stated logarithmic dependence. For p=2 the auxiliary number
field condition can be met in Q(zeta_3); it is unramified at 2, so the valuation
on rational integers is unchanged. This external-to-Lean specialization is
not claimed to be a constructed number-field realization in this repository.

`residual_bounds` verifies the rational units, nonzero expressions, and exact
valuation conversions for (p,alpha,beta)=(2,5,−3), (2,5,−5/3), (3,5,−2).
The second choice absorbs the paper's N+1 shift into the fixed beta, retaining
log(N+2) without a hidden shifted bound.

From these three residual bounds and the internally proved formulas,
`fixed_exceptional_bound` produces S_N≤C log(N+2).
`balanced_fixed_prime_estimate` produces
|R_N+E_N−13 N log 5|≤C log(N+2), **conditional on YuFixedPrimeInput**.
There is no unconditional Lean theorem of this estimate in this checkpoint.

`moving_saving_reduction` proves both directions of the radical/excess
reduction with explicit logarithmic losses. `radical_bound_from_saving` retains
the uniform excess saving as a visible additional hypothesis. Yu's constants
are not asserted uniform over moving primes.

## Scope and verification

No positive linear radical bound, full Yu proof, Bang–Zsigmondy existence
result, intrinsic arithmetic degree or global genus-three inequality is
proved. Exterior-power identities from previous rounds are reused as context;
this round adds arithmetic statements rather than another packet identity.

Run `python3 scripts/check_fixed_s_excess.py`. The supplied regression script
hardcodes `/mnt/data/parshin_radical_excess_round/verification.json`; the checker
runs a temporary copy with **only that output path redirected**. Both script
hashes and the adaptation are recorded. The original archive is untouched.
Factorizations and integer checks are exact; the sample logarithms and their
numerical sum tests are floating point, not kernel certificates.

The adjacent verification receipt records all originating declarations,
transitive axiom collection, local import closure, compiler/config/archive
hashes and unchanged-source checks. Only propext, Classical.choice and
Quot.sound are permitted.

Final verification **PASS**: 3,114 build jobs; all 70 originating declarations
(including generated auxiliary declarations) across seven modules audited
(16/11/10/15/7/3/8); 12-file local import closure; no proof escapes or additional
axioms; source/archive/config/compiler hashes unchanged during verification.
The permitted standard axioms were propext, Classical.choice and Quot.sound.
