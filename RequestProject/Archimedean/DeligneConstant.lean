module

import RequestProject.Archimedean.DeligneConstant_Lemma1
import RequestProject.Archimedean.DeligneConstant_Lemma2
import RequestProject.Archimedean.DeligneConstant_Lemma3
import RequestProject.Archimedean.DeligneConstant_Lemma4

/-!
# Jorgenson's evaluation of Deligne's constant `a(g)` — assembly

Thin assembly file: imports the four lemma files and re-exports the main
results. All definitions and proofs live in:
- `DeligneConstant_Lemma1`: Wentworth formulas (verbatim mirrors) + `jorgensonAg`
- `DeligneConstant_Lemma2`: the `(1−g)` factorization (Theorem 3.13)
- `DeligneConstant_Lemma3`: `a(0)` evaluation (Thm 6.3) + Quillen–Faltings (Thm 7.3)
- `DeligneConstant_Lemma4`: the Riemann–Roch metric (§9, Thm 9.2)

Formalizes the constant-level content of J. Jorgenson, "Degenerating hyperbolic
Riemann surfaces and an evaluation of the constant in Deligne's arithmetic
Riemann-Roch theorem" (May 30, 2019; manuscript completed September 1992).

Historical note (from the paper's own footnotes): the manuscript was completed
in 1992 but held back over the discrepancy between its evaluation of `a(0)` and
published statements (Soulé [So], Wentworth 2008/2012). In Fall 2018 Changwei
Zhou, in his Ph.D. dissertation work, uncovered the inconsistencies between
those published evaluations; Wentworth revisited his computations, confirmed the
needed corrections, and encouraged publication. The paper's two "Additional
Remark" paragraphs (end of §6 and §9) record the resulting agreement.

## What is proved vs assumed

PROVED (pure constant/reallinear algebra, machine-checked):
- `deligne_linear_of_diff`: the formalizable heart of Theorem 3.13 — vanishing
  second differences plus `a(1) = 0` imply `a(g) = (1−g)·a(0)`.
- `deligne_factorization`: with the degeneration input, Deligne's constant is
  `(1−g)·a(0)` with the paper's explicitly evaluated `a(0)`.
- `jorgensonAg_neg_wentworthDeligneAg`: the paper's `a(g)` (Jorgenson sign) is the
  negation of the addendum's `wentworthDeligneAg` — the sign reconciliation.
- `a0_via_cAr`: Theorem 6.3's second form `a(0) = 6·c_{Δ,Ar}(P¹) + 4·log(2π)`.
- `faltings_delta_identity`: Theorem 7.3
  `δ(X) + 8·log(2π) = −6·c_{Δ,Ar}(X) + a(g)` from the three metric relations.
- `riemann_roch_exact_isometry`: Theorem 9.2 — with the Riemann–Roch metric
  the Deligne isomorphism is an *exact* isometry.
- `rr_scale_twelve`, `rr_scale_inv_twelve`: the (9.2)/(9.3) scalings.
- `thm93_first`: Theorem 9.3, `6·h_{RR,O,Ar}(1_O) = 4·log(2π)`.
- `delta_P1`: `δ(P¹) = −4·log(2π)`.
- `rr_delta_relation`: (9.8).

ASSUMED (named analytic/geometric content, never `sorry`):
- `DegenerationInput.diff_rel`, `a1_eq_zero`, `a0_eval`
- `A0SpectralData` (Theorem 6.3's spectral form)
- `MetricRelations` (the three metric relations, incl. Theorem 7.4)
- `DeligneQuillenData.quillen_id` ((9.1), Deligne [D])
- `P1QuillenData.thm41` (Theorem 4.1)

## Sign analysis for §9

With (9.1) as `H_Q^12 = exp(−2r·a(g))·…`, (9.2): `H_RR^12 = exp(+2·a(g))·H_Q^12`,
(9.3): `H_{RR,IC2}^{−12} = exp(+2(1−r)·a(g))·H_{Q,IC2}^{−12}`, the exponents
close: `2 − 2r − 2(1−r) = 0`. Theorem 9.3's proof closes with no extra input
exactly for the `+` sign in Definition 9.1.

## Coordination

The Wentworth stream's formulas are restated VERBATIM as `wentworthJorgensonA0`
etc. (see Lemma 1) because the Lean 4.28 module system currently blocks direct
import. No competing incompatible `a(g)` is defined. The repo's frozen
normalization (decision A) is untouched.
-/
