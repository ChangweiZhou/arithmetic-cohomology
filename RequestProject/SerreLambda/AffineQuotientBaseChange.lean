module

public import RequestProject.SerreLambda.AffineCoefficientBaseChangeUnits
public import RequestProject.SerreLambda.ExtCoefficientFrameRestriction

/-! The actual quotient coefficient map and its tensor identification, with
only literal ideal equality transport of the existing resolution endpoint. -/

@[expose] public section
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct ChangeOfRings
namespace ArithCoh.SerreLambda
open ArithCoh.RelativeCanonical ExtEquationChange

section Adjoint
variable {B S : CommRingCat.{0}} (ρ : B ⟶ S)
    {M : ModuleCat B} {W : ModuleCat S}

/-- A tensor map is the adjoint of its prescribed values on tensor generators. -/
theorem affineCoefficientLinearization_eq_of_one_tmul
    (k : M ⟶ (ModuleCat.restrictScalars ρ.hom).obj W)
    (l : (ModuleCat.extendScalars ρ.hom).obj M ⟶ W)
    (hl : ∀ x : M, l ((1 : S) ⊗ₜ[B, ρ.hom] x) = k x) :
    affineCoefficientLinearization ρ k = l := by
  apply ((ModuleCat.extendRestrictScalarsAdj ρ.hom).homEquiv M W).injective
  rw [affineCoefficientLinearization, Equiv.apply_symm_apply]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact (hl x).symm

/-- The literal scalar coefficient map has the original scalar tensor iso. -/
theorem affineScalarCoefficientLinearization_eq :
    affineCoefficientLinearization ρ (affineScalarCoefficientHom ρ) =
      (equationTermExtendScalarsIso ρ.hom 0 0).hom := by
  apply affineCoefficientLinearization_eq_of_one_tmul
  intro b
  exact equationScalarExtendScalarsIso_one_tmul ρ.hom b

end Adjoint

variable {B S : Type} [CommRing B] [CommRing S] (ρ : B →+* S)
    (I : Ideal B) (J : Ideal S) (hIJ : I ≤ J.comap ρ)

/-- The actual induced map between the two given quotients. -/
def affineQuotientCoeffMap : (B ⧸ I) →+* (S ⧸ J) :=
  Ideal.Quotient.lift I ((Ideal.Quotient.mk J).comp ρ)
    (fun _ hx => Ideal.Quotient.eq_zero_iff_mem.mpr (hIJ hx))

@[simp] theorem affineQuotientCoeffMap_mk (b : B) :
    affineQuotientCoeffMap ρ I J hIJ (Ideal.Quotient.mk I b) =
      Ideal.Quotient.mk J (ρ b) := rfl

/-- The same quotient map, with its actual ambient semilinear action. -/
def affineQuotientCoefficientHom :
    ModuleCat.of B (B ⧸ I) ⟶
      (ModuleCat.restrictScalars ρ).obj (ModuleCat.of S (S ⧸ J)) := by
  refine ModuleCat.semilinearMapAddEquiv ρ _ _ ?_
  refine
    { toFun := affineQuotientCoeffMap ρ I J hIJ
      map_add' := (affineQuotientCoeffMap ρ I J hIJ).map_add
      map_smul' := ?_ }
  intro b x
  simp only [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, map_mul,
    affineQuotientCoeffMap_mk]

omit hIJ in
/-- Only ideal equality transports the original cokernel-defined tensor iso. -/
def equationQuotientBaseChangeAtIdeal (hρ : ρ.Flat) {n : ℕ} (f : Fin n → B)
    (hfI : familyIdeal f = I) (hfJ : familyIdeal (ρ ∘ f) = J) :
    (ModuleCat.extendScalars ρ).obj (ModuleCat.of B (B ⧸ I)) ≅
      ModuleCat.of S (S ⧸ J) := by
  clear hIJ
  subst I
  subst J
  exact equationQuotientExtendScalarsIso ρ hρ f

/-- Its values on tensor generators are the independently induced quotient map. -/
theorem equationQuotientBaseChangeAtIdeal_one_tmul (hρ : ρ.Flat)
    {n : ℕ} (f : Fin n → B) (hfI : familyIdeal f = I)
    (hfJ : familyIdeal (ρ ∘ f) = J) (x : B ⧸ I) :
    (equationQuotientBaseChangeAtIdeal ρ I J hρ f hfI hfJ).hom
        ((1 : S) ⊗ₜ[B, ρ] x) = affineQuotientCoeffMap ρ I J hIJ x := by
  subst I
  subst J
  change (equationQuotientExtendScalarsIso ρ hρ f).hom ((1 : S) ⊗ₜ[B, ρ] x) = _
  rw [equationQuotientExtendScalarsIso_one_tmul]
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

/-- The original quotient endpoint iso is the genuine restriction adjoint. -/
theorem affineQuotientCoefficientLinearization_eq (hρ : ρ.Flat)
    {n : ℕ} (f : Fin n → B) (hfI : familyIdeal f = I)
    (hfJ : familyIdeal (ρ ∘ f) = J) :
    affineCoefficientLinearization (CommRingCat.ofHom ρ)
        (affineQuotientCoefficientHom ρ I J hIJ) =
      (equationQuotientBaseChangeAtIdeal ρ I J hρ f hfI hfJ).hom := by
  apply affineCoefficientLinearization_eq_of_one_tmul
  intro x
  exact equationQuotientBaseChangeAtIdeal_one_tmul ρ I J hIJ hρ f hfI hfJ x

end ArithCoh.SerreLambda
