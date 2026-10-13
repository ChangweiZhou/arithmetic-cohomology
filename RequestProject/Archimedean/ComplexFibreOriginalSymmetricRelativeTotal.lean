import RequestProject.Archimedean.ComplexFibreOriginalOrderedDoubleToSymmetric
import RequestProject.Archimedean.ComplexFibreOriginalSymmetricGlobalAffineUniversal
import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalDoubleSwapDescent
import Mathlib.AlgebraicGeometry.Limits

/-!
# Original symmetric parameter is a genuine ℂ-scheme: total incidence geometry

For the desired symmetric universal divisor the ambient scheme MUST be
X_ℂ ×_(Spec ℂ) Q_glued, not merely the scheme Q_glued itself.

The preceding original quotient source constructs q:B=X_ℂ×_ℂ X_ℂ→Q
and the affine-target factor for every actual swap-invariant map out
of B. The TRUE original pair-structure morphism B→Spec ℂ is invariant
under the original factor exchange, so it descends (without assuming
an abstract Sym² scheme) to a genuine scheme morphism
  β_Q : Q_glued→Spec ℂ
with the exact q/β_Q original compatibility.

Use the universal property of the ACTUAL scheme pullback to define
  T = X_ℂ×_ℂ B → X_ℂ×_ℂ Q_glued,
on the original X-coordinate by identity and on the B-coordinate
by q. This is an honest scheme morphism, not a pointwise unordered
incidence relation.

The original total-space swap fixes the X-coordinate and exchanges
the B-coordinate; q is already swap-invariant. Consequently the new
T-map is invariant under the TRUE original total-space scheme swap,
and its composite with the actual doubled-point closed immersion
D₂↪T is invariant under the induced D₂-swap.

This is the correct geometric incidence CARRIER for descending the
real degree-two Cartier subscheme, including its doubled diagonal.
It does NOT yet construct the descended closed subscheme in X×Q:
one must descend the original product ideal through this map and
establish effective Cartier and finite-flat degree two there.
There is no rank-two claim about D₂→Q (generically degree four).

Source-only U; no Lean/Lake/CI/kernel check.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- The ACTUAL glued symmetric quotient has a canonical complex
structure morphism, obtained from the PREVIOUSLY constructed real
affine-target quotient, applied to the original swap-invariant
ordered-pair structure map B→Spec ℂ. -/
noncomputable def complexFibreOriginalSymmetricGluedToBase :
    complexFibreOriginalSymmetricGluedScheme C σ ⟶
      Spec (CommRingCat.of ℂ) :=
  complexFibreOriginalSymmetricGlobalAffineTargetFactor
    C σ (complexFibreOriginalOrderedPairToBase C σ)
    (complexFibreOriginalOrderedPairSwap_base C σ)

/-- The ACTUAL q respects the complex base on every scheme point
and on its entire structure sheaf; this is an equality of scheme
morphisms, not merely an underlying analytic observation. -/
theorem complexFibreOriginalSymmetricGluedToBase_fac :
    complexFibreOriginalGlobalSymmetricQuotient C σ ≫
      complexFibreOriginalSymmetricGluedToBase C σ =
      complexFibreOriginalOrderedPairToBase C σ :=
  complexFibreOriginalSymmetricGlobalAffineTargetFactor_fac
    C σ (complexFibreOriginalOrderedPairToBase C σ)
    (complexFibreOriginalOrderedPairSwap_base C σ)

/-- The precise base-changed original curve over the ACTUAL
symmetric quotient candidate Q. This is the relative ambient
scheme for the universal effective degree-two Cartier divisor. -/
abbrev complexFibreOriginalSymmetricRelativeTotal : Scheme :=
  pullback (complexFibreMap C σ)
    (complexFibreOriginalSymmetricGluedToBase C σ)

/-- TRUE scheme morphism
  T = X_ℂ×_ℂ B → X_ℂ×_ℂ Q,
fixing the original curve coordinate and using the SAME q on the
original ordered parameter coordinate. -/
noncomputable def complexFibreOriginalOrderedTotalToSymmetricTotal :
    complexFibreOriginalOrderedDoubleTotal C σ ⟶
      complexFibreOriginalSymmetricRelativeTotal C σ := by
  let first : complexFibreOriginalOrderedDoubleTotal C σ ⟶
      complexFibre C σ :=
    pullback.fst (complexFibreMap C σ)
      (complexFibreOriginalOrderedPairToBase C σ)
  let second : complexFibreOriginalOrderedDoubleTotal C σ ⟶
      complexFibreOriginalSymmetricGluedScheme C σ :=
    complexFibreOriginalOrderedDoubleProjection C σ ≫
      complexFibreOriginalGlobalSymmetricQuotient C σ
  have h : first ≫ complexFibreMap C σ =
      second ≫ complexFibreOriginalSymmetricGluedToBase C σ := by
    dsimp only [first, second]
    calc
      pullback.fst (complexFibreMap C σ)
          (complexFibreOriginalOrderedPairToBase C σ) ≫
          complexFibreMap C σ =
        complexFibreOriginalOrderedDoubleProjection C σ ≫
          complexFibreOriginalOrderedPairToBase C σ :=
        pullback.condition _ _
      _ = complexFibreOriginalOrderedDoubleProjection C σ ≫
            (complexFibreOriginalGlobalSymmetricQuotient C σ ≫
              complexFibreOriginalSymmetricGluedToBase C σ) := by
            rw [complexFibreOriginalSymmetricGluedToBase_fac]
      _ = (complexFibreOriginalOrderedDoubleProjection C σ ≫
            complexFibreOriginalGlobalSymmetricQuotient C σ) ≫
              complexFibreOriginalSymmetricGluedToBase C σ := by
            rw [Category.assoc]
  exact pullback.lift first second h

/-- The genuine original relative-total map fixes the ACTUAL
complex-curve coordinate. -/
theorem complexFibreOriginalOrderedTotalToSymmetricTotal_first :
    complexFibreOriginalOrderedTotalToSymmetricTotal C σ ≫
      pullback.fst (complexFibreMap C σ)
        (complexFibreOriginalSymmetricGluedToBase C σ) =
      pullback.fst (complexFibreMap C σ)
        (complexFibreOriginalOrderedPairToBase C σ) :=
  pullback.lift_fst _ _ _

/-- The same original relative-total morphism has the EXACT
symmetric parameter q∘projection, not a choice of a quotient
from an artificial quadratic algebra. -/
theorem complexFibreOriginalOrderedTotalToSymmetricTotal_second :
    complexFibreOriginalOrderedTotalToSymmetricTotal C σ ≫
      pullback.snd (complexFibreMap C σ)
        (complexFibreOriginalSymmetricGluedToBase C σ) =
      complexFibreOriginalOrderedDoubleProjection C σ ≫
        complexFibreOriginalGlobalSymmetricQuotient C σ :=
  pullback.lift_snd _ _ _

/-- The relative-total map T→X×Q is invariant under the
ACTUAL original scheme transposition of ordered parameters,
including the original nilpotent structure, because it leaves
X fixed and q is swap-invariant. -/
theorem complexFibreOriginalOrderedTotalToSymmetricTotal_swap :
    complexFibreOriginalOrderedDoubleTotalSwap C σ ≫
      complexFibreOriginalOrderedTotalToSymmetricTotal C σ =
      complexFibreOriginalOrderedTotalToSymmetricTotal C σ := by
  apply pullback.hom_ext
  · calc
      (complexFibreOriginalOrderedDoubleTotalSwap C σ ≫
          complexFibreOriginalOrderedTotalToSymmetricTotal C σ) ≫
          pullback.fst (complexFibreMap C σ)
            (complexFibreOriginalSymmetricGluedToBase C σ) =
        complexFibreOriginalOrderedDoubleTotalSwap C σ ≫
          (complexFibreOriginalOrderedTotalToSymmetricTotal C σ ≫
            pullback.fst (complexFibreMap C σ)
              (complexFibreOriginalSymmetricGluedToBase C σ)) := by
              rw [Category.assoc]
      _ = complexFibreOriginalOrderedDoubleTotalSwap C σ ≫
          pullback.fst (complexFibreMap C σ)
            (complexFibreOriginalOrderedPairToBase C σ) := by
            rw [complexFibreOriginalOrderedTotalToSymmetricTotal_first]
      _ = pullback.fst (complexFibreMap C σ)
            (complexFibreOriginalOrderedPairToBase C σ) :=
          complexFibreOriginalOrderedDoubleTotalSwap_first C σ
      _ = complexFibreOriginalOrderedTotalToSymmetricTotal C σ ≫
            pullback.fst (complexFibreMap C σ)
              (complexFibreOriginalSymmetricGluedToBase C σ) := by
            rw [complexFibreOriginalOrderedTotalToSymmetricTotal_first]
  · calc
      (complexFibreOriginalOrderedDoubleTotalSwap C σ ≫
          complexFibreOriginalOrderedTotalToSymmetricTotal C σ) ≫
          pullback.snd (complexFibreMap C σ)
            (complexFibreOriginalSymmetricGluedToBase C σ) =
        complexFibreOriginalOrderedDoubleTotalSwap C σ ≫
          (complexFibreOriginalOrderedTotalToSymmetricTotal C σ ≫
            pullback.snd (complexFibreMap C σ)
              (complexFibreOriginalSymmetricGluedToBase C σ)) := by
              rw [Category.assoc]
      _ = complexFibreOriginalOrderedDoubleTotalSwap C σ ≫
          (complexFibreOriginalOrderedDoubleProjection C σ ≫
            complexFibreOriginalGlobalSymmetricQuotient C σ) := by
            rw [complexFibreOriginalOrderedTotalToSymmetricTotal_second]
      _ = (complexFibreOriginalOrderedDoubleTotalSwap C σ ≫
          complexFibreOriginalOrderedDoubleProjection C σ) ≫
            complexFibreOriginalGlobalSymmetricQuotient C σ := by
            rw [Category.assoc]
      _ = (complexFibreOriginalOrderedDoubleProjection C σ ≫
          complexFibreOriginalOrderedPairSwap C σ) ≫
            complexFibreOriginalGlobalSymmetricQuotient C σ := by
            rw [complexFibreOriginalOrderedDoubleTotalSwap_projection]
      _ = complexFibreOriginalOrderedDoubleProjection C σ ≫
            (complexFibreOriginalOrderedPairSwap C σ ≫
              complexFibreOriginalGlobalSymmetricQuotient C σ) := by
            rw [Category.assoc]
      _ = complexFibreOriginalOrderedDoubleProjection C σ ≫
            complexFibreOriginalGlobalSymmetricQuotient C σ := by
            rw [complexFibreOriginalGlobalSymmetricQuotient_swap_invariant]
      _ = complexFibreOriginalOrderedTotalToSymmetricTotal C σ ≫
            pullback.snd (complexFibreMap C σ)
              (complexFibreOriginalSymmetricGluedToBase C σ) := by
            rw [complexFibreOriginalOrderedTotalToSymmetricTotal_second]

/-- The actual original doubled-point closed subscheme D₂ is mapped
to the genuine relative curve X_ℂ×_ℂ Q, preserving the entire
original product-ideal nonreduced scheme. The image is not yet
asserted to be a descended Cartier divisor. -/
noncomputable def complexFibreOriginalDoubleToSymmetricIncidence :
    complexFibreOriginalOrderedDoubleScheme C σ ⟶
      complexFibreOriginalSymmetricRelativeTotal C σ :=
  complexFibreOriginalOrderedDoubleImmersion C σ ≫
    complexFibreOriginalOrderedTotalToSymmetricTotal C σ

/-- The original universal double incidence morphism is invariant
under the TRUE relative scheme involution τ_D, not merely invariant
on its underlying complex closed-point support. -/
theorem complexFibreOriginalDoubleToSymmetricIncidence_swap :
    complexFibreOriginalOrderedDoubleSchemeSwap C σ ≫
      complexFibreOriginalDoubleToSymmetricIncidence C σ =
    complexFibreOriginalDoubleToSymmetricIncidence C σ := by
  let j := complexFibreOriginalOrderedDoubleImmersion C σ
  let τD := complexFibreOriginalOrderedDoubleSchemeSwap C σ
  let τT := complexFibreOriginalOrderedDoubleTotalSwap C σ
  let t := complexFibreOriginalOrderedTotalToSymmetricTotal C σ
  change τD ≫ (j ≫ t) = j ≫ t
  calc
    τD ≫ (j ≫ t) = (τD ≫ j) ≫ t := by rw [Category.assoc]
    _ = (j ≫ τT) ≫ t := by
      rw [complexFibreOriginalOrderedDoubleSchemeSwap_immersion]
    _ = j ≫ (τT ≫ t) := by rw [Category.assoc]
    _ = j ≫ t := by
      rw [complexFibreOriginalOrderedTotalToSymmetricTotal_swap]

/-- The true relative incidence morphism has the previously
constructed finite D₂→Q as its quotient parameter coordinate. -/
theorem complexFibreOriginalDoubleToSymmetricIncidence_second :
    complexFibreOriginalDoubleToSymmetricIncidence C σ ≫
      pullback.snd (complexFibreMap C σ)
        (complexFibreOriginalSymmetricGluedToBase C σ) =
      complexFibreOriginalOrderedDoubleToSymmetric C σ := by
  change (complexFibreOriginalOrderedDoubleImmersion C σ ≫
      complexFibreOriginalOrderedTotalToSymmetricTotal C σ) ≫
      pullback.snd (complexFibreMap C σ)
        (complexFibreOriginalSymmetricGluedToBase C σ) =
    complexFibreOriginalOrderedDoubleToSymmetric C σ
  rw [Category.assoc,
    complexFibreOriginalOrderedTotalToSymmetricTotal_second]
  rfl

end ArithCoh.Archimedean
