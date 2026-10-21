import LocalTemperedNativeCoverAction
import TemperedFundamentalGroups.Tempered.BaseChange

/-!+# Restriction of the actual rational-point action along an actual cover

The existing base-change fibre equivalence carries the full rational Galois
action to the action at the restricted rational point. The proof is on
the original pairs of algebraic cover coordinates and special-fibre points.
No action-compatibility square is a premise.

Draft pending scoped verification.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Pi1.Orbifold TemperedFundamentalGroups

namespace Iut.SourceFaithful.LocalTemperedNativeCoverRationalRestriction

open LocalTemperedRationalPoint
universe u
variable {K Ω : Type u} [Field K] [Field Ω] [Algebra K Ω]
  (O : ValuationSubring K) [IsDiscreteValuationRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O] [Algebra.IsAlgebraic K Ω]
  {R : Type u} [CommRing R] [Algebra K R] [Algebra R K]
  {R' : Type u} [CommRing R'] [Algebra K R'] [Algebra R' K]
  [Algebra R R'] [IsScalarTower K R R'] [IsScalarTower R R' K]
  [Algebra R Ω] [Algebra R' Ω] [IsScalarTower R R' Ω]
  [IsScalarTower K R Ω] [IsScalarTower K R' Ω]
  [IsScalarTower R K Ω] [IsScalarTower R' K Ω]
  {A : Type u} [Group A] [MulSemiringAction A R] [SMulCommClass A K R]
  {A' : Type u} [Group A'] [MulSemiringAction A' R'] [SMulCommClass A' K R']
  (mu : OrbMap R A R' A') (V : ValuationSubring Ω)
  (hV : V.comap (algebraMap K Ω) = O)

/-- Restrict the algebraic coordinate after applying the SAME sigma, while
retaining the identical special-fibre cover point. -/
theorem preRational_restrict (sigma : Ω ≃ₐ[K] Ω) (X : TempObj O R A)
    (q : TempObj.PreFibre Ω V hV (X.baseChange mu)) :
    TempObj.bcPreRes mu V hV X
        (TempObj.preGalois hV (X.baseChange mu) (rationalAut R' sigma)
          (mem_valuation_iff O V hV sigma) q) =
      TempObj.preGalois hV X (rationalAut R sigma)
        (mem_valuation_iff O V hV sigma) (TempObj.bcPreRes mu V hV X q) := by
  apply Subtype.ext
  apply Prod.ext
  · ext a
    rfl
  · rfl

/-- The ORIGINAL full tempered cover map commutes with the full rational
action at the restricted point, on every actual cover and arrow. -/
theorem rationalAction_restrict (sigma : Ω ≃ₐ[K] Ω) :
    temperedPi1Map mu V hV (rationalAction O R' A' V hV sigma) =
      rationalAction O R A V hV sigma := by
  apply FibreAut.ext
  intro X x
  obtain ⟨y, rfl⟩ := (TempObj.bcFibreEquiv mu V hV X).surjective x
  obtain ⟨q, rfl⟩ := Quotient.mk_surjective y
  change TempObj.bcFibreEquiv mu V hV X
      ((rationalAction O R' A' V hV sigma).app (X.baseChange mu)
        ((TempObj.bcFibreEquiv mu V hV X).symm
          ((TempObj.bcFibreEquiv mu V hV X) (Quotient.mk _ q)))) =
    (rationalAction O R A V hV sigma).app X
      ((TempObj.bcFibreEquiv mu V hV X) (Quotient.mk _ q))
  rw [Equiv.symm_apply_apply]
  change Quotient.mk _ (TempObj.bcPreRes mu V hV X
      (TempObj.preGalois hV (X.baseChange mu) (rationalAut R' sigma)
        (mem_valuation_iff O V hV sigma) q)) =
    Quotient.mk _ (TempObj.preGalois hV X (rationalAut R sigma)
      (mem_valuation_iff O V hV sigma) (TempObj.bcPreRes mu V hV X q))
  exact congrArg (Quotient.mk _) (preRational_restrict O mu V hV sigma X q)

end Iut.SourceFaithful.LocalTemperedNativeCoverRationalRestriction

#print axioms Iut.SourceFaithful.LocalTemperedNativeCoverRationalRestriction.preRational_restrict
#print axioms Iut.SourceFaithful.LocalTemperedNativeCoverRationalRestriction.rationalAction_restrict
