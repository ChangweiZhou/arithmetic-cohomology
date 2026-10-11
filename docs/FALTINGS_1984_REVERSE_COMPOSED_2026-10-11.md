# Faltings 1984 — composed reverse chain on existing branch (2026-10-11)

**Working branch:** `codex/faltings-branch`. No new branch, no merge to `main`, no changes to the accepted `RequestProject/Faltings.lean` root.

**Primary source:** G. Faltings, *Calculus on arithmetic surfaces* (1984): Theorem 6, printed pp. 411–416; Theorem 3, pp. 405–406; Hodge index Theorem 4, p. 409; effective-divisor estimate in the proof of Theorem 8, pp. 421–422. This is the arithmetic DIVISOR zeta, never spectral zeta.

## What is actually composed

Three new Lean files **reuse the already existing named declarations** contributed by the concurrent Noether/RR/Hodge and §8 tracks:

1. `RequestProject/Faltings/Calculus/ReverseNodeNoetherToRR.lean`:
   `noether_node_family_of_powered_mumford`
   (original node-cotangent length and real/complex place correction, from
   `DRR.Noether.PoweredComparison`)
   feeds `rr_with_noether_constant_of_three_rules`
   (Noether's numerical constant plus source-faithful three-case induction).
   Endpoint: `rr_of_actual_node_noether_three_insertion_rules`.
   It does **not** supply the powered Mumford integral/metric comparison,
   the geometric `κ=⟨ω,ω⟩` identification, the metric Serre isometry,
   the local insertion rules, or a decomposition of ALL original divisors.

2. `RequestProject/Faltings/Calculus/ReverseNoetherRRHodgeZetaGlue.lean`:
   the Noether-constant/three-rule RR deduction yields an actual `hRR`
   *within the generic symmetric-intersection interface*. This is passed
   to `hodge_index_nonpos_of_rr_theta` separately for all section differences.
   The resulting inequalities, plus independent **section adjunction**, feed
   `effective_section_sum_quadratic_nonneg`. A *geometric equality*
   one-sided geometric class-expansion bound `hClassExpansion`
   (NOT the target zeta bound) turns this into Faltings's p. 422
   effective-divisor bound, which is fed to
   `divisorClass_lambda_coercive`.
   Endpoint: `reverse_noether_rr_theta_to_zeta_gaussian`.
   **No RR, Hodge sign, effective-divisor inequality or Gaussian lower bound
   is an input of this endpoint.**

3. `RequestProject/Faltings/Calculus/ReverseNodeNoetherToZetaGaussian.lean`:
   the actual-node Noether producer discharges the numerical
   `hNoether` premise of (2). Endpoint:
   `reverse_original_node_noether_to_zeta_gaussian`.
   Thus a single conditional chain now runs
   `powered Mumford + node heights → χ(ω) → RR → theta/Hodge → effective sections → coercive λ`.

The declaration is deliberately *conditional*. It is not the full
source-level Faltings Theorem 6, Theorem 3, Theorem 4 or Theorem 8.

## Exact remaining **geometry** and non-circularity firewall

- **N (Noether):** produce the powered integral Mumford lattice comparison
  and its archimedean norm on the original semistable surface; its proof
  must not use the same Faltings RR theorem being reconstructed here.
  Attach `κ` to the actual canonical self-intersection, and
  `lambda` to the original normalized determinant Euler characteristic.
- **R (RR):** construct the actual intersection pairing and finite divisor
  decomposition; prove the horizontal/vertical/infinite increments
  (including Theorem 1's actual point insertion **isometry**, not just
  the algebraic map); prove metrized Serre duality.
- **H (Hodge):** actual theta-Picard finite-type comparison and numerical
  height growth for the original degree-zero section differences.
  The Néron–Tate height's nonnegativity alone is not the full global
  geometric Hodge index theorem.
- **Z (zeta):** actual finite base-change section decomposition,
  adjunction and exact `hClassExpansion` including archimedean signs,
  and coercivity on the finitely generated Mordell–Weil/class lattice.
  The Gaussian class bound alone does not establish an original fixed-class
  pole, unit-orbit counting, or the globally uniform majorant.

**Dependency cycle guard:** Faltings's original §6 Noether proof cites RR.
The present *backward* implication is logically legitimate ONLY as a
conditional theorem unless the powered Mumford comparison and local insertion
producers are established independently of the very RR conclusion. Never
deduce unconditional RR by routing its proof through itself.

## Focused verification, not a thousand-module rebuild

`RequestProject/Verification/FaltingsReverseCompositeAudit.lean`
imports the final composite and prints axioms for all three endpoints.
The source bytes are on GitHub; **NO Lean typecheck, kernel audit,
or current-commit CI run has passed for these additions**.
No `sorry`/standalone `axiom` appears in the new sources, but a source
scan is NOT certification.

Run only in a workspace with Lean 4.28.0, pinned Mathlib cache and focused
compilation. First compile the two small pre-existing WIP imports
`NoetherToRRReverse` and `RRToHodgeReverse`, then the three new sources;
finally run:

```sh
timeout 280s lake env lean RequestProject/Verification/FaltingsReverseCompositeAudit.lean
```

Do not merge into the accepted umbrella root before actual green checks.
The current GitHub Actions minute budget has been a blocker; nothing was
triggered here.

## Immediate next proof target

The next useful **producer**, not another conditional restatement, is the
original `hClassExpansion`: compute the intersection of an effective
horizontal divisor represented by a section with the arithmetic divisor
`D₀+E+Σ λ_v F_v + C + div(f)`. Connect to the existing
`ArakelovFractionalLineDegree`, finite Cartier intersection and Green norm
producers. This must retain the factors `2gd` and the archimedean
weights. In parallel, the separate §8 Green-to-Epstein comparison and
unit balancing must be verified, not duplicated.

All further work remains on the same branch, with accepted independent
main-branch changes compared before selective cherry-picks.


## Source-sign correction and stronger p.422 producer

A follow-up inspection of Faltings p.422 shows that the vertical correction
`V` is negative semidefinite. The exact expansion therefore retains
`⟨V,V⟩`, which is generally **not zero**:

    ⟨D,D⟩ + d⟨D,ω⟩
    = ⟨D₀+E,D₀+E⟩ + 2gdλ + d⟨ω,D₀+E⟩ + ⟨V,V⟩.

Since `⟨V,V⟩≤0`, the required class-expression interface is a `≤`
inequality, **not equality**. The original two composite modules were
corrected at commits `7347929` and `cf6b2bb` to preserve this sign.

`RequestProject/Faltings/Calculus/ReverseDivisorClassExpansion.lean`
(commits `4327669` and `9443d78`) now DERIVES the exact expansion and
one-sided bound from explicit individual local intersection formulas:
principal divisor orthogonality, fibre self-square, horizontal-fibre
degree, canonical-fibre degree `2g-2`, vertical orthogonality, and vertical
nonpositivity. Its theorem
`divisor_zeta_gaussian_of_actual_vertical_components`
then reuses the existing section adjunction/Hodge inequality and the
coercive-square-completion producer to deduce the Gaussian lower bound.
No premise assumes the assembled class expansion or the Gaussian
conclusion. The remaining inputs are local geometric pairing identities,
not further generic scalar-zeta interfaces.

**Next concrete geometric target:** produce the specific horizontal/
canonical-fibre rules and principal orthogonality from the actual
Arakelov divisor and metrized fractional-line constructions; then
attach the original section decomposition and vertical correction
from the regular semistable model. The previously accepted §3 Green
and §2 Cartier work should be reused, not repeated.

The focused audit was updated to print the axioms of this exact
vertical-square theorem and its two consumers. It remains UNRUN;
the new Lean files are source-only drafts until compiler certification.
