import RequestProject.Archimedean.ComplexFibreOriginalLengthTwoCoordinateCovariance
import Mathlib.LinearAlgebra.Prod

/-!
# True coordinate-transition cocycle on the original length-two point fibre

Two ACTUAL regular-function sections y₁,y₂ of one original affine
complex-fibre chart determine two normalized length-two quotient maps
T_{y₁}, T_{y₂}. Their common first coordinate is the original point
evaluation. Their second coordinate differs by the exact ratio of
the actual divided-difference derivatives

   J₁₂(z,w) = dslope(y₁,z,w) / dslope(y₂,z,w).

This gives a genuine invertible diagonal change-of-frame on the
existing original two-point quotient. For THREE actual original
parameters, the transition maps satisfy the full composition cocycle,
not just a determinant scalar equation. At collision their Jacobian
is the ratio of the actual Kähler derivatives y₁'(z)/y₂'(z).

No positive line metric, global theta identity, or artificial
section quotient comparison is assumed. Arbitrary chart overlap
descent still requires transport along original affine restrictions;
these maps are the local algebraic inputs to that construction.
Uncompiled source.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (p : ComplexRationalPoint C σ) (W : (complexFibre C σ).Opens)
  (i : W ≤ (complexFibreChosenChart C σ hSmooth p).affineOpen)
  (a : ComplexFibreChartSectionRing C σ hSmooth p)
  (hW : W = (complexFibre C σ).basicOpen a)
  (r : ComplexFibreAffinePoint C σ W)
  (z w : ℂ)
  (hz : z ∈ (complexFibrePrincipalChart C σ hSmooth p W i a hW r).target)

local instance originalLengthTwoTransitionAlgebra :
    Algebra ℂ (ComplexFibreOpenSectionRing C σ W) :=
  affineSectionAlgebra (complexFibreMap C σ) W

/-- The true original-coordinate transition scalar, computed from
the actual two affine regular sections' divided differences. -/
def complexFibreOriginalLengthTwoTransitionScalar
    (y1 y2 : ComplexFibreOpenSectionRing C σ W) :
    ℂ :=
  complexFibreOriginalSectionDSlope
      C σ hSmooth p W i a hW r z y1 w /
  complexFibreOriginalSectionDSlope
      C σ hSmooth p W i a hW r z y2 w

/-- Original geometric quotient coordinate transition:
the actual point value stays fixed and the derivative-like
quotient is rescaled by the literal divided-difference Jacobian. -/
def complexFibreOriginalLengthTwoTransition
    (y1 y2 : ComplexFibreOpenSectionRing C σ W) :
    ℂ × ℂ →ₗ[ℂ] ℂ × ℂ :=
  LinearMap.prod
    (LinearMap.fst ℂ ℂ ℂ)
    (complexFibreOriginalLengthTwoTransitionScalar
      C σ hSmooth p W i a hW r z w y1 y2 •
      LinearMap.snd ℂ ℂ ℂ)

theorem complexFibreOriginalLengthTwoTransition_apply
    (y1 y2 : ComplexFibreOpenSectionRing C σ W) (v : ℂ × ℂ) :
    complexFibreOriginalLengthTwoTransition
      C σ hSmooth p W i a hW r z w y1 y2 v =
      (v.1,
       complexFibreOriginalLengthTwoTransitionScalar
         C σ hSmooth p W i a hW r z w y1 y2 * v.2) := by
  rfl

/-- This is the ACTUAL map-level change of the original
quotient coordinates for every original affine section. -/
theorem complexFibreOriginalLengthTwoReparametrized_change
    (y1 y2 s : ComplexFibreOpenSectionRing C σ W)
    (h1 : complexFibreOriginalSectionDSlope
      C σ hSmooth p W i a hW r z y1 w ≠ 0)
    (h2 : complexFibreOriginalSectionDSlope
      C σ hSmooth p W i a hW r z y2 w ≠ 0) :
    complexFibreOriginalLengthTwoReparametrizedEvaluation
      C σ hSmooth p W i a hW r z hz y2 w h2 s =
    complexFibreOriginalLengthTwoTransition
      C σ hSmooth p W i a hW r z w y1 y2
      (complexFibreOriginalLengthTwoReparametrizedEvaluation
        C σ hSmooth p W i a hW r z hz y1 w h1 s) := by
  rw [complexFibreOriginalLengthTwoReparametrizedEvaluation_apply,
    complexFibreOriginalLengthTwoReparametrizedEvaluation_apply,
    complexFibreOriginalLengthTwoTransition_apply]
  apply Prod.ext
  · rfl
  · change
      complexFibreOriginalSectionDSlope
        C σ hSmooth p W i a hW r z s w /
      complexFibreOriginalSectionDSlope
        C σ hSmooth p W i a hW r z y2 w =
        (complexFibreOriginalSectionDSlope
          C σ hSmooth p W i a hW r z y1 w /
         complexFibreOriginalSectionDSlope
          C σ hSmooth p W i a hW r z y2 w) *
        (complexFibreOriginalSectionDSlope
          C σ hSmooth p W i a hW r z s w /
         complexFibreOriginalSectionDSlope
          C σ hSmooth p W i a hW r z y1 w)
    field_simp [h1,h2]
    ring

/-- Genuine 1-cocycle from THREE original regular sections.
It is equality of linear maps on the WHOLE two-dimensional
quotient coordinate carrier, not only equality of determinants. -/
theorem complexFibreOriginalLengthTwoTransition_cocycle
    (y1 y2 y3 : ComplexFibreOpenSectionRing C σ W)
    (h1 : complexFibreOriginalSectionDSlope
      C σ hSmooth p W i a hW r z y1 w ≠ 0)
    (h2 : complexFibreOriginalSectionDSlope
      C σ hSmooth p W i a hW r z y2 w ≠ 0)
    (h3 : complexFibreOriginalSectionDSlope
      C σ hSmooth p W i a hW r z y3 w ≠ 0) :
    (complexFibreOriginalLengthTwoTransition
      C σ hSmooth p W i a hW r z w y2 y3).comp
        (complexFibreOriginalLengthTwoTransition
          C σ hSmooth p W i a hW r z w y1 y2) =
      complexFibreOriginalLengthTwoTransition
        C σ hSmooth p W i a hW r z w y1 y3 := by
  apply LinearMap.ext
  intro v
  rw [LinearMap.comp_apply,
    complexFibreOriginalLengthTwoTransition_apply,
    complexFibreOriginalLengthTwoTransition_apply,
    complexFibreOriginalLengthTwoTransition_apply]
  apply Prod.ext
  · rfl
  · change
      (complexFibreOriginalSectionDSlope
         C σ hSmooth p W i a hW r z y2 w /
       complexFibreOriginalSectionDSlope
         C σ hSmooth p W i a hW r z y3 w) *
      ((complexFibreOriginalSectionDSlope
         C σ hSmooth p W i a hW r z y1 w /
        complexFibreOriginalSectionDSlope
         C σ hSmooth p W i a hW r z y2 w) * v.2) =
      (complexFibreOriginalSectionDSlope
         C σ hSmooth p W i a hW r z y1 w /
       complexFibreOriginalSectionDSlope
         C σ hSmooth p W i a hW r z y3 w) * v.2
    field_simp [h2,h3]
    ring

/-- At actual point collision the coefficient is precisely the
ratio of original Kähler derivatives, not an arbitrary tangent. -/
theorem complexFibreOriginalLengthTwoTransition_diagonal
    (y1 y2 : ComplexFibreOpenSectionRing C σ W) :
    complexFibreOriginalLengthTwoTransitionScalar
      C σ hSmooth p W i a hW r z z y1 y2 =
      complexFibrePrincipalChartDerivativeLinear
        C σ hSmooth p W i a hW r z hz y1 /
      complexFibrePrincipalChartDerivativeLinear
        C σ hSmooth p W i a hW r z hz y2 := by
  simp only [complexFibreOriginalLengthTwoTransitionScalar,
    complexFibreOriginalSectionDSlope, dslope_same]
  rfl

end ArithCoh.Archimedean
