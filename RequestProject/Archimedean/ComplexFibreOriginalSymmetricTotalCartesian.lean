import RequestProject.Archimedean.ComplexFibreOriginalSymmetricRelativeTotal
import RequestProject.Archimedean.ComplexFibreOriginalGlobalSymmetricFinite
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-!
# Faltings symmetric universal double: ORIGINAL TOTAL SPACE IS BASE CHANGE

The original ordered parameter B=X_ℂ×_ℂ X_ℂ carries its
genuine finite quotient map q:B→Q_glued. Iteration 86
constructed the actual structure morphism Q→Spec ℂ,
and the canonical relative total-space map
    t : X_ℂ×_ℂ B → X_ℂ×_ℂ Q
which fixes the original X_ℂ coordinate and uses q on
the genuine B coordinate.

This file proves that the ENTIRE original total curve T_B
is the SCHEME-THEORETIC base change of T_Q along q:
    T_B ----t----> T_Q
     |              |
   π_B             π_Q
     |              |
     v              v
     B ------q----> Q.

The proof is an exact cancellation of pullback squares.
The outer square T_B→X_ℂ over B→Spec ℂ is a genuine
pullback by original definition. The right square
T_Q→X_ℂ over Q→Spec ℂ is also a true pullback.
The q/base structure-morphism equality and the
already checked-at-source total-space projection
identities identify the pasted square with the outer
original pullback. Mathlib `IsPullback.of_right` then
supplies the ACTUAL cartesian square retaining the
original sheaf and nonreduced diagonal.

As a new consequence t is FINITE by base-change stability
of the existing finite original q. This is a necessary
geometric input for faithfully-flat/effective descent,
but finite does NOT imply flat and we do not assert that
q is faithfully flat or that the original universal
degree-two ideal has descended to Q.

Source U; no Lean/Lake/CI/kernel verification.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- The canonical original total T_B→T_Q is LITERALLY
the base change of the original quotient q:B→Q as a
cartesian square of SCHEMES, not only a equality of
point sets or a presumed tensor-ring isomorphism. -/
theorem complexFibreOriginalOrderedTotalToSymmetricTotal_isPullback :
    IsPullback
      (complexFibreOriginalOrderedTotalToSymmetricTotal C σ)
      (complexFibreOriginalOrderedDoubleProjection C σ)
      (pullback.snd (complexFibreMap C σ)
        (complexFibreOriginalSymmetricGluedToBase C σ))
      (complexFibreOriginalGlobalSymmetricQuotient C σ) := by
  let f := complexFibreMap C σ
  let βB := complexFibreOriginalOrderedPairToBase C σ
  let βQ := complexFibreOriginalSymmetricGluedToBase C σ
  let q := complexFibreOriginalGlobalSymmetricQuotient C σ
  let t := complexFibreOriginalOrderedTotalToSymmetricTotal C σ
  let πB := complexFibreOriginalOrderedDoubleProjection C σ
  let πQ := pullback.snd f βQ
  have hb : q ≫ βQ = βB :=
    complexFibreOriginalSymmetricGluedToBase_fac C σ
  have hOuter : IsPullback (t ≫ pullback.fst f βQ)
      πB f (q ≫ βQ) := by
    rw [complexFibreOriginalOrderedTotalToSymmetricTotal_first C σ, hb]
    exact IsPullback.of_hasPullback f βB
  have hRight : IsPullback (pullback.fst f βQ) πQ f βQ :=
    IsPullback.of_hasPullback f βQ
  exact hOuter.of_right
    (complexFibreOriginalOrderedTotalToSymmetricTotal_second C σ)
    hRight

/-- The original cartesian relative-total map is genuinely
FINITE under exactly the existing original generic-fibre
smoothness hypothesis, because the bottom quotient q is
finite and finite scheme morphisms are stable under
arbitrary scheme-theoretic base change.

No flatness or rank-two descent is inferred. -/
theorem complexFibreOriginalOrderedTotalToSymmetricTotal_isFinite
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) :
    IsFinite (complexFibreOriginalOrderedTotalToSymmetricTotal C σ) := by
  letI : IsFinite
      (complexFibreOriginalGlobalSymmetricQuotient C σ) :=
    complexFibreOriginalGlobalSymmetricQuotient_isFinite
      C σ hSmooth
  exact MorphismProperty.of_isPullback
    (complexFibreOriginalOrderedTotalToSymmetricTotal_isPullback C σ)
    inferInstance

end ArithCoh.Archimedean
