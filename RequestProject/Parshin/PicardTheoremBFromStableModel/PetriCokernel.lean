import RequestProject.Parshin.PicardXLH.Length
import Mathlib.LinearAlgebra.Quotient.Basic

/-! Cokernel transport for an actual multiplication map. The coordinate
isomorphisms must come from the constructed source and target bases. -/
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardTheoremBFromStableModel
open PicardXLH
variable {R S T : Type*} [CommRing R] [AddCommGroup S] [Module R S]
  [AddCommGroup T] [Module R T]

lemma actual_petri_range (s : R) (μ : S →ₗ[R] T)
    (a : S ≃ₗ[R] PetriCoordinates R) (b : T ≃ₗ[R] PetriCoordinates R)
    (h : ∀ x, b (μ x)=petriMul s (a x)) :
    (LinearMap.range μ).map b.toLinearMap=LinearMap.range (petriMul s) := by
  ext y
  rw [Submodule.mem_map, LinearMap.mem_range]
  constructor
  · rintro ⟨t,⟨x,rfl⟩,rfl⟩
    exact ⟨a x,(h x).symm⟩
  · rintro ⟨x,rfl⟩
    refine ⟨μ (a.symm x),⟨a.symm x,rfl⟩,?_⟩
    simpa using h (a.symm x)

/-- Actual cokernel, using the transported multiplication map rather than
assuming its desired quotient as a hypothesis. -/
def actualPetriCokernelEquiv (s : R) (μ : S →ₗ[R] T)
    (a : S ≃ₗ[R] PetriCoordinates R) (b : T ≃ₗ[R] PetriCoordinates R)
    (h : ∀ x, b (μ x)=petriMul s (a x)) :
    (T ⧸ LinearMap.range μ) ≃ₗ[R] ResiduePair s :=
  (Submodule.Quotient.equiv _ _ b (actual_petri_range s μ a b h)).trans
    (petriCokernelEquiv s)
theorem actual_petri_cokernel_length (s : R) (μ : S →ₗ[R] T)
    (a : S ≃ₗ[R] PetriCoordinates R) (b : T ≃ₗ[R] PetriCoordinates R)
    (h : ∀ x, b (μ x)=petriMul s (a x)) :
    Module.length R (T ⧸ LinearMap.range μ)=
      2*Module.length R (R ⧸ Ideal.span {s}) := by
  rw [(actualPetriCokernelEquiv s μ a b h).length_eq]
  change Module.length R (Fin 2→R ⧸ Ideal.span {s})=_
  rw [Module.length_pi_of_fintype]
  simp [two_mul]
end ArithCoh.Parshin.PicardTheoremBFromStableModel
