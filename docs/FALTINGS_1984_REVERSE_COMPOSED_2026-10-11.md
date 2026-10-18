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


## 2026-10-11 reverse iteration: actual infinite-place fibre extension and joined p.422 endpoint

The original 1984 paper's p.422 equality was checked against the supplied
page image. The negative vertical correction `⟨C,C⟩≤0` was retained
in the preceding corrected numerical expansion. We have now removed
several **hypotheses** from that expansion using actual formal divisor
and existing numerical special-fibre producers:

- `ArakelovInfiniteFibreExtension.lean` (`6358ea0`) constructs the
  §2 infinite-fibre extension of a supplied finite-divisor Arakelov
  intersection restriction and generic degree. Its fibre coefficients
  are indexed by the **actual** `NumberField.InfinitePlace K` and
  use `InfinitePlace.mult` (1 for real, 2 for complex). Symmetry and
  bilinearity are proved for the constructed extension. It PROVES
  `(A,F_∞)=deg(A_f) λ`, `(ω,F_∞)=deg(ω_f)λ`, and `F_∞²=0`.
  This is not a construction of the finite-divisor Green pairing:
  `finiteI` and `degree` remain separate real geometric producers.

- `ReverseFibreWeightedMatrixBridge.lean` (`cebc833`) combines the
  three infinity-fibre identities with the existing
  `WeightedFibreHodge.fibreIntersection_nonpos` on a full
  positive-multiplicity connected or disconnected special fibre.
  Instead of assuming `⟨C,C⟩≤0`, it assumes the *geometric matrix
  identification* `⟨C,C⟩=componentIntersection M u u` and proves
  the sign from `M` symmetry, weighted fibre orthogonality and
  nonnegative off-diagonal intersections. The resulting p.422
  class-expansion inequality is an explicit derived theorem.

- `ReverseThetaClassCoercivity.lean` (`90edbb3`) removes the supplied
  numerical Hodge-coercivity conclusion: from the preexisting reverse
  RR/theta identity `⟨E,E⟩=-2[K:Q] h_NT(E)` and an explicit genuine
  Mordell–Weil height lower bound, it *derives*
  `κ‖E‖²≤-⟨E,E⟩`. The quantitative height lower bound remains
  genuine arithmetic geometry, not a fake assumption about the target
  intersection sign.

- `ReverseNoetherToOriginalFibreGaussian.lean` (`045cf5d`) is the
  single named conditional consumer assembling these sources with
  existing `NoetherReverse` (actual node lengths),
  `NoetherToRRReverse` (three-rule divisor induction),
  `RRToHodgeReverse` (theta coefficient comparison), and
  `EffectiveDivisorQuadraticBound` (section adjunction).
  It derives the exact coercive Gaussian lower bound of p.421-422
  **without hNoether, hRR, hHodge, hClassExpansion,
  hVerticalNegative, hFibreDegreePairing, or hClassCoercive
  as theorem premises**.

The remaining live assumptions are the actual finite-divisor
intersection restriction and geometric degree; principal-divisor
vanishing, true section-to-divisor presentation, local vertical matrix
identification and orthogonalities; the powered metrized Mumford
comparison independently of RR; metrized Serre, actual horizontal/
vertical/infinity Euler-characteristic insertion rules; actual
theta-height comparison and a positive-definite Mordell–Weil
lattice norm. These are explicitly in the new theorem signature.
The still-open normalizations and geometric identifications cannot
be inferred from the formal extension alone.

**Verification:** Source files were pushed on the CURRENT branch
and statically checked for named declarations and absence of literal
`sorry`, `admit`, `axiom` declarations. A dedicated audit file
`RequestProject/Verification/FaltingsOriginalInfiniteFibreCompositeAudit.lean`
(`8b8bfdc`) imports the final endpoint and prints the axioms for
the actual source-level substeps. It has NOT been executed with Lean.
There is no installed Lean/Lake executable here, external DNS is
unavailable and no GitHub Actions job was dispatched. Thus these are
not kernel-certified and remain OUTSIDE the accepted umbrella import.

The next nonredundant geometric task is to construct the **finite-part
intersection restriction** from local Cartier lengths plus the
actual Green divisor norms, then prove principal vanishing and the
geometric matrix projection. That is where this reverse path now
encounters the original §2–§3 forward frontier.


## Finite Cartier/Green and infinity-extension agreement — concurrent source merge

The concurrently published §2 proof sources have been inspected and REUSED,
not duplicated:
`ArakelovLocalKernelReverse.lean` builds the weighted finite
Cartier-length and Green kernels;
`ArakelovPairingReverse.lean` extends their pair to the finite-support
integral/real Arakelov divisor group, proving symmetry and additive
pairing from local kernel symmetry;
`ArakelovPrincipalPresentationReverse.lean` handles repeated
**base-scalar** principal changes; and
`ArakelovSectionGaugeReverse.lean` relates base-section pullback to
an actual metrized fractional-ideal transport.

`ArakelovFiniteKernelInfinityGluing.lean` (commits `4a28b54`,
`81b40cc`) now identifies the concurrent finite-sum pairing
**definitionally** with this iteration's `arakelovInfinityExtension`:
it constructs `finiteKernelAdditiveIntersection` from Finsupp sums,
constructs `finiteGenericDegreeHom` from `finiteGenericDegree_add`,
and proves equality of the FULL arithmetic pairing for arbitrary
formal finite/infinite divisors. Thus the `finiteI` and `degree`
inputs of `ReverseNoetherToOriginalFibreGaussian` have a concrete
same-branch producer based on finite Cartier quotient lengths and
Green reciprocity.

The product-formula principal-vanishing theorem for the concurrent
explicit pairing is transported to our extension, but ONLY in its
stated **nonzero base-field scalar** case. The p.422 arbitrary
principal `(f)`, for `f ∈ K(X)^×`, requires the genuine surface
meromorphic divisor, its section-restriction and global
finite-support/codimension-one descent. No substitution of
base-scalar invariance for that missing theorem is claimed.

### Normalization source audit

The ORIGINAL 1984 paper, printed p.391 (PDF page 6), says an
archimedean divisor `E∞ = ∑ r_v F_v` rescales the metric at place
`v` by `exp(-r_v)`; its arithmetic degree is weighted by
`ε_v=1` at real and `ε_v=2` at complex embeddings.
Therefore the mass is **`∑ ε_v r_v`**, as implemented by
`InfinitePlace.mult` in both concurrent formulas. This was
checked against the rendered printed page, not an OCR guess.
The p.422 coefficient `2gd λ` is consistent with
`(A,F)=dλ` and `(ω,F)=(2g-2)λ`.

`FaltingsOriginalInfiniteFibreCompositeAudit.lean` was updated
(commit `ebb7a1e`) to check this identification and principal
cancellation along with the reverse §6→§8 composite. All new modules
remain **unverified Lean drafts**; no available Lean/Lake compiler or
GitHub Actions run has checked them in this session.


### Diagonal self-intersection correction in the concurrent §2 producer

The concurrent `ArakelovLocalKernelReverse.lean` was corrected at
`740ab48`: it no longer assigns a finite length to
`A/(f_p,f_p)`. Such a self-intersection quotient is generally
not finite length. The proper Cartier-length premise now applies
**only to p ≠ q**, while `selfFinite(p)` supplies the geometric
diagonal via the still-open adjunction/moving comparison.

`ArakelovFiniteKernelInfinityGluing.lean` was updated at
`1f69b4b` to use precisely the corrected signature:
`[DecidableEq Prime]`, a `p ≠ q` local length certificate, and a
separate `selfFinite` argument. The definitional equality between
the resulting full Cartier/Green pairing and our infinity-extension
formula remains intact. This is a **source-compatible repair**, not
a claim that diagonal geometric self-intersection has been proved.
The overall conditional `ReverseNoetherToOriginalFibreGaussian`
endpoint still requires real geometric diagonal, finite support and
principal-divisor realization before it can be instantiated on the
original arithmetic surface.


### Principal-gauge sign synchronized to printed p.392

The concurrent §2 producer corrected `arakelovPairingReverse_base_principal_zero`
at `ae02eb5` to reflect the original gauge sign. Printed p.392 gives

    r_v((f)) = - integral_{X_v} log||f||_v dμ_v.

For a nonzero BASE scalar `x`, both the finite trace and infinite
coefficient in its product-formula calculation therefore appear with
a leading minus relative to the positive log-mass expressions.
Our `ArakelovFiniteKernelInfinityGluing.lean` was updated at
`e1bda4e` to require the corrected negative
`finiteKernelPair = -deg(D)*log(principalFiniteMass x)` and
`infiniteFibreMass(principal_∞) = -log(principalArchimedeanMass x)`.
Their sum vanishes by the independently established product formula.

This is compatible with p.391: an ARBITRARY coefficient `r_v`
rescales the metric by `exp(-r_v)`, and the arithmetic degree
weights it by `ε_v`. For a PRINCIPAL divisor the coefficient
itself has the extra negative sign from p.392. Neither the
infinite-fibre pairing nor the p.422 coefficient `2gd λ` is
altered by this gauge correction.
