module
public import RequestProject.Parshin.PrymTriple.ModelAlgebra
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.PrymTriple
variable {R : Type*} [CommRing R]

/-- Separate the regular elliptic coordinate from the two regular genus-two
coordinates. The displayed canonical sections restrict to these coordinates. -/
def canonicalRestrictions : (Fin 3 → R) ≃ₗ[R] R × (Fin 2 → R) where
  toFun s := (s 0, ![s 1,s 2])
  invFun s := ![s.1,s.2 0,s.2 1]
  left_inv := by intro s; ext i; fin_cases i <;> rfl
  right_inv := by intro s; apply Prod.ext; rfl; ext i; fin_cases i <;> rfl
  map_add' := by intros; apply Prod.ext; rfl; ext i; fin_cases i <;> rfl
  map_smul' := by intros; apply Prod.ext; rfl; ext i; fin_cases i <;> rfl

/-- The degree-six factor's two canonical sections restrict separately to its
elliptic components. -/
def factorRestrictions : (Fin 2 → R) ≃ₗ[R] R × R where
  toFun s := (s 0,s 1)
  invFun s := ![s.1,s.2]
  left_inv := by intro s; ext i; fin_cases i <;> rfl
  right_inv := by intro s; rfl
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

/-- Lift individual component restrictions through the standard base-change
comparison. The spanning calculation is supplied by the explicit coordinate
equivalence, rather than assumed for the columns of A. -/
theorem unit_frame_from_restrictions [IsLocalRing R] {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module (IsLocalRing.ResidueField R) V]
    (A : Matrix (Fin n) (Fin n) R)
    (comparison coordinates : (Fin n → IsLocalRing.ResidueField R) ≃ₗ[IsLocalRing.ResidueField R] V)
    (h : ∀ j, comparison ((A.map (IsLocalRing.residue R)).col j)=
      coordinates (Pi.single j 1)) : IsUnit A.det := by
  let B := A.map (IsLocalRing.residue R)
  have he : comparison.toLinearMap.comp B.mulVecLin=coordinates.toLinearMap := by
    apply (Pi.basisFun (IsLocalRing.ResidueField R) (Fin n)).ext
    intro j
    simpa [B,LinearMap.comp_apply,Matrix.mulVecLin_apply,Matrix.mulVec_single_one] using h j
  have hs : Function.Surjective B.mulVec := by
    intro y
    refine ⟨coordinates.symm (comparison y),comparison.injective ?_⟩
    exact (LinearMap.congr_fun he _).trans (coordinates.apply_symm_apply _)
  apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
  rw [RingHom.map_det]
  exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det B).mp
    (Matrix.mulVec_surjective_iff_isUnit.mp hs))

theorem canonical_basis_from_restrictions [IsLocalRing R]
    (A : Matrix (Fin 3) (Fin 3) R)
    (comparison : (Fin 3 → IsLocalRing.ResidueField R) ≃ₗ[IsLocalRing.ResidueField R]
      IsLocalRing.ResidueField R × (Fin 2 → IsLocalRing.ResidueField R))
    (h : ∀ j, comparison ((A.map (IsLocalRing.residue R)).col j)=
      canonicalRestrictions (Pi.single j 1)) : IsUnit A.det :=
  unit_frame_from_restrictions A comparison canonicalRestrictions h

theorem factor_basis_from_restrictions [IsLocalRing R]
    (A : Matrix (Fin 2) (Fin 2) R)
    (comparison : (Fin 2 → IsLocalRing.ResidueField R) ≃ₗ[IsLocalRing.ResidueField R]
      IsLocalRing.ResidueField R × IsLocalRing.ResidueField R)
    (h : ∀ j, comparison ((A.map (IsLocalRing.residue R)).col j)=
      factorRestrictions (Pi.single j 1)) : IsUnit A.det :=
  unit_frame_from_restrictions A comparison factorRestrictions h

end ArithCoh.Parshin.PrymTriple
