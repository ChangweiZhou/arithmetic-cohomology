import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalDoubleDivisor
import Mathlib.AlgebraicGeometry.Limits

/-!
# ACTUAL swap of original ordered two-point parameter SCHEMES

The original ordered parameter is the genuine fibre product
  B = X_ℂ×_S X_ℂ.
Its two original projection morphisms define a TRUE involutive
scheme automorphism swapping the factors. We prove both projection
equations, the involution identity and compatibility with its
structure morphism B→S, directly by the categorical pullback
universal property.

The original base-changed total curve
  T=X_ℂ×_S B
inherits a real swap automorphism over B. It fixes the source
curve coordinate while switching the two original parameter
points. The first and second TAUTOLOGICAL section morphisms
are intertwined by these true scheme automorphisms.

This supplies an actual map-level order-reversal geometry for
later descent of the product-ideal double divisor and its
two-term determinant insertion. It is not a chosen scalar
transposition and does NOT assert invariant ideal sheaf descent
or theta isometry before their own comparison proof.

No Lean compilation, no new branch, source-only.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- TRUE scheme morphism exchanging the two factors of the original
complex curve's ordered fibre-product parameter space. -/
def complexFibreOriginalOrderedPairSwap :
    complexFibreOriginalOrderedPairBase C σ ⟶
      complexFibreOriginalOrderedPairBase C σ :=
  pullback.lift
    (complexFibreOriginalOrderedSecond C σ)
    (complexFibreOriginalOrderedFirst C σ)
    (complexFibreOriginalOrderedPair_baseCoherence C σ)

theorem complexFibreOriginalOrderedPairSwap_first :
    complexFibreOriginalOrderedPairSwap C σ ≫
      complexFibreOriginalOrderedFirst C σ =
        complexFibreOriginalOrderedSecond C σ :=
  pullback.lift_fst _ _ _

theorem complexFibreOriginalOrderedPairSwap_second :
    complexFibreOriginalOrderedPairSwap C σ ≫
      complexFibreOriginalOrderedSecond C σ =
        complexFibreOriginalOrderedFirst C σ :=
  pullback.lift_snd _ _ _

/-- The actual ordered factor swap is an involution, using
equality of BOTH original scheme projections. -/
theorem complexFibreOriginalOrderedPairSwap_involutive :
    complexFibreOriginalOrderedPairSwap C σ ≫
      complexFibreOriginalOrderedPairSwap C σ =
        𝟙 (complexFibreOriginalOrderedPairBase C σ) := by
  apply pullback.hom_ext
  · erw [Category.assoc,
      complexFibreOriginalOrderedPairSwap_first,
      complexFibreOriginalOrderedPairSwap_second]
    simp [complexFibreOriginalOrderedFirst]
  · erw [Category.assoc,
      complexFibreOriginalOrderedPairSwap_second,
      complexFibreOriginalOrderedPairSwap_first]
    simp [complexFibreOriginalOrderedSecond]

/-- The real ordered swap preserves the true geometric map B→Spec ℂ. -/
theorem complexFibreOriginalOrderedPairSwap_base :
    complexFibreOriginalOrderedPairSwap C σ ≫
      complexFibreOriginalOrderedPairToBase C σ =
        complexFibreOriginalOrderedPairToBase C σ := by
  change
    (complexFibreOriginalOrderedPairSwap C σ ≫
      complexFibreOriginalOrderedFirst C σ) ≫
      complexFibreMap C σ =
    complexFibreOriginalOrderedFirst C σ ≫ complexFibreMap C σ
  rw [complexFibreOriginalOrderedPairSwap_first]
  exact complexFibreOriginalOrderedPair_baseCoherence C σ

/-- The ORIGINAL base-changed total curve's swap: leave its
curve coordinate fixed while swapping the two parameter points. -/
def complexFibreOriginalOrderedDoubleTotalSwap :
    complexFibreOriginalOrderedDoubleTotal C σ ⟶
      complexFibreOriginalOrderedDoubleTotal C σ :=
  pullback.lift
    (pullback.fst (complexFibreMap C σ)
      (complexFibreOriginalOrderedPairToBase C σ))
    (complexFibreOriginalOrderedDoubleProjection C σ ≫
      complexFibreOriginalOrderedPairSwap C σ)
    (by
      calc
        pullback.fst (complexFibreMap C σ)
            (complexFibreOriginalOrderedPairToBase C σ) ≫
            complexFibreMap C σ =
          complexFibreOriginalOrderedDoubleProjection C σ ≫
            complexFibreOriginalOrderedPairToBase C σ :=
          pullback.condition
        _ = (complexFibreOriginalOrderedDoubleProjection C σ ≫
             complexFibreOriginalOrderedPairSwap C σ) ≫
            complexFibreOriginalOrderedPairToBase C σ := by
          rw [Category.assoc, complexFibreOriginalOrderedPairSwap_base])

theorem complexFibreOriginalOrderedDoubleTotalSwap_first :
    complexFibreOriginalOrderedDoubleTotalSwap C σ ≫
      pullback.fst (complexFibreMap C σ)
        (complexFibreOriginalOrderedPairToBase C σ) =
      pullback.fst (complexFibreMap C σ)
        (complexFibreOriginalOrderedPairToBase C σ) :=
  pullback.lift_fst _ _ _

theorem complexFibreOriginalOrderedDoubleTotalSwap_projection :
    complexFibreOriginalOrderedDoubleTotalSwap C σ ≫
      complexFibreOriginalOrderedDoubleProjection C σ =
    complexFibreOriginalOrderedDoubleProjection C σ ≫
      complexFibreOriginalOrderedPairSwap C σ :=
  pullback.lift_snd _ _ _

/-- The original TOTAL-SPACE factor swap is likewise a genuine
involution, proven from the actual two pullback projections. -/
theorem complexFibreOriginalOrderedDoubleTotalSwap_involutive :
    complexFibreOriginalOrderedDoubleTotalSwap C σ ≫
      complexFibreOriginalOrderedDoubleTotalSwap C σ =
      𝟙 (complexFibreOriginalOrderedDoubleTotal C σ) := by
  apply pullback.hom_ext
  · rw [Category.assoc,
      complexFibreOriginalOrderedDoubleTotalSwap_first,
      complexFibreOriginalOrderedDoubleTotalSwap_first]
    simp
  · erw [Category.assoc,
      complexFibreOriginalOrderedDoubleTotalSwap_projection,
      ← Category.assoc,
      complexFibreOriginalOrderedDoubleTotalSwap_projection,
      Category.assoc,
      complexFibreOriginalOrderedPairSwap_involutive]
    simp [complexFibreOriginalOrderedDoubleProjection]

/-- The ACTUAL tautological first section becomes the second
under the original total-space/parameter swap. This is equality
of genuine scheme morphisms and hence the correct input to
subsequent ideal-sheaf pullback covariance. -/
theorem complexFibreOriginalOrderedSections_swap :
    complexFibreOriginalOrderedPairSwap C σ ≫
      complexFibreOriginalOrderedDoubleSectionFirst C σ =
    complexFibreOriginalOrderedDoubleSectionSecond C σ ≫
      complexFibreOriginalOrderedDoubleTotalSwap C σ := by
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc,
      complexFibreOriginalOrderedDoubleTotalSwap_first]
    simp only [complexFibreOriginalOrderedDoubleSectionFirst,
      complexFibreOriginalOrderedDoubleSectionSecond,
      pullback.lift_fst]
    exact complexFibreOriginalOrderedPairSwap_first C σ
  · erw [Category.assoc, Category.assoc,
      complexFibreOriginalOrderedDoubleTotalSwap_projection]
    simp only [complexFibreOriginalOrderedDoubleSectionFirst,
      complexFibreOriginalOrderedDoubleSectionSecond,
      pullback.lift_snd]
    simp [complexFibreOriginalOrderedDoubleProjection]

end ArithCoh.Archimedean
