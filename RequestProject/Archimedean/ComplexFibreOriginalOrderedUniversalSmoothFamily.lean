import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalDoubleDivisor
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# The ORIGINAL universal ordered two-point family is smooth of relative dimension one

Let hSmooth be the genuine generic-fibre relative dimension-one
smoothness of the original arithmetic curve C.  The existing
\`complexFibreMap_smoothOfRelativeDimensionOne\` theorem transports
this to the actual original complex fibre X_C→Spec(C).

The ACTUAL universal ordered relative curve

   T = X_C ×_{Spec(C)} (X_C ×_{Spec(C)} X_C)
   π : T → B = X_C ×_{Spec(C)} X_C

is the genuine base change of the ORIGINAL complex-fibre morphism.
Smoothness of relative dimension one is stable under base change.
This file specializes that Mathlib theorem to the previously built
real universal ordered family.  It is NOT an independently assumed
smoothness property of a synthetic quadratic family.

The remaining next geometric theorem is that the two actual
tautological sections of π have *invertible regular Cartier ideals*
and their conormal lines satisfy all original chart restrictions.
Smoothness alone does not supply the relative Cartier-section
theorem unless that implication is constructed.

Source only: no Lean compilation, no workflow, no new branch.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- The genuine universal ordered pair total curve is RELATIVELY
SMOOTH of dimension one over the original ordered parameter B,
directly from the original generic-fibre smoothness and the
actual complex-fibre base-change theorem. -/
theorem complexFibreOriginalOrderedDoubleProjection_smoothOne
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) :
    SmoothOfRelativeDimension 1
      (complexFibreOriginalOrderedDoubleProjection C σ) := by
  letI : SmoothOfRelativeDimension 1 (complexFibreMap C σ) :=
    complexFibreMap_smoothOfRelativeDimensionOne C σ hSmooth
  change SmoothOfRelativeDimension 1
    (pullback.snd
      (complexFibreMap C σ)
      (complexFibreOriginalOrderedPairToBase C σ))
  letI : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension 1) :=
    smoothOfRelativeDimension_isStableUnderBaseChange 1
  exact MorphismProperty.pullback_snd _ _
    (inferInstance : SmoothOfRelativeDimension 1 (complexFibreMap C σ))

end ArithCoh.Archimedean
