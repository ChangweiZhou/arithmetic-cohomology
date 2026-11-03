module

public import RequestProject.Mumford.OriginalS6CanonicalCoverLift
public import RequestProject.Mumford.OriginalS6OmegaTwoAtlasCechModelTransport

/-!
# Exact original S6 identity for two independently chosen affine atlases

This is the concrete cross-cover determinant normalization test for
the original Mumford/DRR curve. The prior file constructed, from
the actual chosen S6 model, a genuine finite projective model on
EVERY original finite affine cover, with the original P0, P1,
differential and determinant frames preserved *literally*.

The native `curveCoverModelDeterminant` can now compare two of these
independently lifted models. Unlike Picard-class comparisons, the
result is an actual O_K-linear equivalence of determinant modules.
This file proves that equivalence is the IDENTITY in the original
arithmetic S6 coordinates.

The proof uses the earlier `originalS6AtlasDeterminant_natural`
and the `originalS6AtlasLiftDeterminant_eq_refl` theorem for
each cover. No generic determinant scalar is selected, no
cohomology torsion is discarded, and no arbitrary Mumford map
is among the inputs.

This removes the cover-choice factor from the ORIGINAL S6
determinant line, with the precise grading/sign convention
inherited from the native cone determinant transport.

The original finite-divisor norm remains an independent geometric
arrow: the norm of omega|E must be identified with Q2/Q1 as an
integral map compatible with original Cartier insertion.
Nor does this give Mumford-13, its orders or the metric comparison.

SOURCE CANDIDATE; no Lean/Lake/Actions or axiom audit was run.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.SerreLambda ArithCoh.DRR.Divisor

namespace ArithCoh.Mumford.OriginalS6Divisor

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
  (L : C.X.Modules) (hL : LocallyRankOne L)

/-- The original S6 determinant of cohomology is *literally unchanged*
when its native model is realized on two different true affine covers.

The comparison is the ACTUAL geometric cover-model determinant map
of the pre-existing S4/S6 implementation; it is not a new map defined
to be the identity, nor an equality of only determinant ideal classes. -/
theorem originalS6TwoCoversLiftedDeterminant_eq_refl
    (U V : FiniteAffineCover C.X) :
    originalS6TwoAtlasDeterminant C L hL
        (originalS6ModelOnCover C L hL U)
        (originalS6ModelOnCover C L hL V)
        (originalS6AtlasFrame0 C L hL U)
        (originalS6AtlasFrame1 C L hL U)
        (originalS6AtlasFrame0 C L hL V)
        (originalS6AtlasFrame1 C L hL V) =
      LinearEquiv.refl (𝓞 K) (arithmeticLambdaLine C L hL) := by
  have h := originalS6AtlasDeterminant_natural C L hL
    (originalS6ModelOnCover C L hL U)
    (originalS6ModelOnCover C L hL V)
    (originalS6AtlasFrame0 C L hL U)
    (originalS6AtlasFrame1 C L hL U)
    (originalS6AtlasFrame0 C L hL V)
    (originalS6AtlasFrame1 C L hL V)
  change
    (originalS6TwoAtlasDeterminant C L hL
      (originalS6ModelOnCover C L hL U)
      (originalS6ModelOnCover C L hL V)
      (originalS6AtlasFrame0 C L hL U)
      (originalS6AtlasFrame1 C L hL U)
      (originalS6AtlasFrame0 C L hL V)
      (originalS6AtlasFrame1 C L hL V)).trans
        (originalS6AtlasLiftDeterminant C L hL V) =
      originalS6AtlasLiftDeterminant C L hL U at h
  rw [originalS6AtlasLiftDeterminant_eq_refl C L hL V,
      originalS6AtlasLiftDeterminant_eq_refl C L hL U,
      LinearEquiv.trans_refl] at h
  exact h

/-- The ACTUAL original dualizing/Hodge determinant has trivial
cover-choice comparison under its literal original S6 models.
There is no arbitrary omega frame or generic section in the theorem. -/
theorem originalOmegaS6TwoCoversDeterminant_eq_refl
    (U V : FiniteAffineCover C.X) :
    originalS6TwoAtlasDeterminant C (omegaLine C).sheaf
        (omegaLine C).rankOne
        (originalOmegaS6OnCover C U)
        (originalOmegaS6OnCover C V)
        (originalS6AtlasFrame0 C (omegaLine C).sheaf (omegaLine C).rankOne U)
        (originalS6AtlasFrame1 C (omegaLine C).sheaf (omegaLine C).rankOne U)
        (originalS6AtlasFrame0 C (omegaLine C).sheaf (omegaLine C).rankOne V)
        (originalS6AtlasFrame1 C (omegaLine C).sheaf (omegaLine C).rankOne V) =
      LinearEquiv.refl (𝓞 K)
        (dualizingLambdaLine C) :=
  originalS6TwoCoversLiftedDeterminant_eq_refl C
    (omegaLine C).sheaf (omegaLine C).rankOne U V

/-- The corresponding original omega² determinant, the source of
the nontrivial Mumford exponent-13 comparison, has exactly the same
verified-by-construction cover-choice normalization. -/
theorem originalOmegaSquaredS6TwoCoversDeterminant_eq_refl
    (U V : FiniteAffineCover C.X) :
    originalS6TwoAtlasDeterminant C (omegaSquaredSheaf C)
        (omegaSquared_locallyRankOne C)
        (originalOmegaSquaredS6OnCover C U)
        (originalOmegaSquaredS6OnCover C V)
        (originalS6AtlasFrame0 C (omegaSquaredSheaf C)
          (omegaSquared_locallyRankOne C) U)
        (originalS6AtlasFrame1 C (omegaSquaredSheaf C)
          (omegaSquared_locallyRankOne C) U)
        (originalS6AtlasFrame0 C (omegaSquaredSheaf C)
          (omegaSquared_locallyRankOne C) V)
        (originalS6AtlasFrame1 C (omegaSquaredSheaf C)
          (omegaSquared_locallyRankOne C) V) =
      LinearEquiv.refl (𝓞 K)
        (omegaSquaredLambdaLine C) :=
  originalS6TwoCoversLiftedDeterminant_eq_refl C
    (omegaSquaredSheaf C) (omegaSquared_locallyRankOne C) U V

end ArithCoh.Mumford.OriginalS6Divisor
