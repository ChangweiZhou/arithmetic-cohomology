# DRR CP2: separately presented plane-hypersurface residue comparison

**Date:** 2026-10-11. **Branch:** codex/drr-branch. **Status:** mathematically checked but Lean source UNCOMPILED.

## Existing results reused without duplication

The repository's original PlaneResidueNaturality already constructs the genuine quotient algebra equivalence q: R[X,Y]/(wF) ≃ₐ[R] R[X,Y]/(F), the gradient/residue of the rescaled equation in the old presentation, and equation-unit independence of a local adjunction map *after* identifying the two quotient rings. PlaneSmoothResidue independently constructs the original Kähler module, its first fundamental-sequence map and its residue for EVERY hypersurface equation. This iteration fills the missing connection between the two separately presented Kähler/residue modules.

## New original-geometric producer

PlanePresentationUnitComparison.lean:

1. Proves q takes the ORIGINAL coordinate generators and partial derivatives of wF to the old coordinates and the original rescaledPartial.
2. Constructs the actual universal Kähler map Ω[R[X,Y]/(wF)⁄R] →ₗ[R] Ω[R[X,Y]/(F)⁄R] using KaehlerDifferential.map along q, and derives its semilinearity from that genuine algebra structure.
3. Proves, first on dX and dY and then by the original formsMap_surjective and formsBasis expansion on EVERY intrinsic Kähler form η:

       rescaledResidue_F,w(kaehlerIdentification η)
         = q(residueMap_(wF) η).

4. Derives smoothness of the wF derivative chart from smoothness of the original F derivative chart via the explicit partial-unit equation and q.
5. Identifies the independently constructed ORIGINAL residue linear equivalences on smooth derivative charts.
6. Uses their bijectivity to produce an R-linear equivalence of the two distinct intrinsic Kähler modules, rather than assuming the desired isomorphism.

No target MumfordIso, Picard-class substitution, new axiom or metric normalization is introduced.

## What this does NOT prove

- The FULL adjunction between the two separately presented hypersurfaces still needs transport of the actual conormal module, its dual, the ambient top-exterior determinant and the appropriate overlap cocycle. The already proven in-frame equation-independence is not itself the resulting separate-presentation sheaf isomorphism.
- General étale coordinate changes, the original arithmetic-surface global cotangent complex and discriminant determinant gluing remain open.
- The canonical Mumford comparison section, local valuation identification, and Quillen/Deligne/Faltings metric normalization and final arithmetic-degree identity remain open.

## Verification

- The exact Python regression tests 12,000 randomly sampled evaluations over Q[ε]/(ε²), with nonconstant ambient polynomial units w=c(1+εP(X,Y)), and checks independent new-gradient residue evaluation against transported rescaled residue on arbitrary polynomial differential coefficients, d(wF) vanishing and inverse-unit cocycles. It passed locally. This is NOT a Lean kernel check.
- Static proof-escape and import checks passed locally.
- There is no lean/lake executable or Mathlib cache in the working container; all new Lean theorems are UNCOMPILED candidates and #print axioms was NOT executed. No GitHub Actions minutes were consumed.

Focused compilation in a compatible checkout:

    lake build RequestProject.Mumford.PlanePresentationUnitComparison
    lake env lean RequestProject/Mumford/PlanePresentationUnitComparisonAudit.lean
    python3 tests/drr_plane_separate_quotient_residue_regression.py

Next along the critical path: combine this actual separate-presentation Kähler/residue equivalence with the already constructed conormal and normal-dual equation-unit action, then prove transport of the full original plane adjunction across F↦wF, including mixed étale-chart overlap cocycles. Prioritize kernel verification of the existing CP2 source chain.
