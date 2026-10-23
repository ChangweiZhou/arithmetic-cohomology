module

public import RequestProject.SerreLambda.ExtEquationLocalizationRows
public import RequestProject.SerreLambda.ExtEquationChangeConormalRestriction
public import RequestProject.SerreLambda.ExtSheafCoefficientRestriction

/-! The existing quotient and scalar tensor identifications have the actual
coefficient maps on tensor generators. These identities identify the tensor
squares induced by genuine geometric coefficient frames. -/

@[expose] public section
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct ChangeOfRings
namespace ArithCoh.SerreLambda
open ArithCoh.RelativeCanonical ExtEquationChange

section Adjoint
variable {B S : CommRingCat.{0}} (β : B ⟶ S)
  {M : ModuleCat B} {W : ModuleCat S}

/-- The adjoint of a coefficient map retains that exact map on 1 tensor x. -/
theorem affineCoefficientLinearization_one_tmul
    (k : M ⟶ (ModuleCat.restrictScalars β.hom).obj W) (x : M) :
    affineCoefficientLinearization β k ((1 : S) ⊗ₜ[B, β.hom] x) = k x := by
  have h := ConcreteCategory.congr_hom (affineCoefficientLinearization_unit β k) x
  rw [ModuleCat.comp_apply, ModuleCat.extendRestrictScalarsAdj_unit_app_apply] at h
  exact h

end Adjoint

variable {B S : Type} [CommRing B] [CommRing S]

/-- The actual scalar endpoint tensor map is multiplication by the coefficient image. -/
theorem equationScalarExtendScalarsIso_one_tmul (ρ : B →+* S) (b : B) :
    (equationTermExtendScalarsIso ρ 0 0).hom ((1 : S) ⊗ₜ[B, ρ] b) = ρ b := by
  letI := ρ.toAlgebra
  change equationTermBaseChange B S 0 0 ((1 : S) ⊗ₜ[B] b) = ρ b
  rw [equationTermBaseChange_tmul, one_smul]
  rfl

/-- The original cokernel-defined quotient tensor iso retains the genuine
coefficient quotient map. No replacement endpoint map is chosen. -/
theorem equationQuotientExtendScalarsIso_one_tmul (ρ : B →+* S) (hρ : ρ.Flat)
    {n : ℕ} (f : Fin n → B) (x : B ⧸ familyIdeal f) :
    (equationQuotientExtendScalarsIso ρ hρ f).hom ((1 : S) ⊗ₜ[B, ρ] x) =
      equationQuotientCoeffMap ρ f x := by
  letI := ρ.toAlgebra
  obtain ⟨y, rfl⟩ := equationAugmentation_surjective f x
  have h := ConcreteCategory.congr_hom
    (equationQuotientExtendScalarsIso_projection ρ hρ f) ((1 : S) ⊗ₜ[B] y)
  change (equationQuotientExtendScalarsIso ρ hρ f).hom
      ((1 : S) ⊗ₜ[B] equationAugmentation f y) =
    equationAugmentation (ρ ∘ f)
      (equationTermBaseChange B S n 0 ((1 : S) ⊗ₜ[B] y)) at h
  rw [h, equationTermBaseChange_tmul, one_smul]
  change Ideal.Quotient.mk (familyIdeal (ρ ∘ f))
      (equationZeroEquiv S n (equationTermCoeffMap ρ n 0 y)) =
    equationQuotientCoeffMap ρ f
      (Ideal.Quotient.mk (familyIdeal f) (equationZeroEquiv B n y))
  rw [equationTermCoeffMap_zero_coordinate, equationQuotientCoeffMap_mk]

end ArithCoh.SerreLambda
