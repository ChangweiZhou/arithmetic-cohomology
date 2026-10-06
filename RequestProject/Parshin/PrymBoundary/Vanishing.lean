module
public import RequestProject.Parshin.PrymBoundary.Supports
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.PrymBoundary
open PrymPair
variable {R : Type*} [CommRing R] [IsDomain R]

theorem first_zero_collision (a : Fin 8 → R) (h : (branchMatrix a).det=0) :
    ∃ i j : Fin 8, ({i,j} : Edge) ∈ edges₁ ∧ a i=a j := by
  rw [seven_factor_determinant] at h
  simp only [branchDet,mul_eq_zero,sub_eq_zero] at h
  rcases h with (((((h | h) | h) | h) | h) | h) | h
  · exact ⟨1,0,by decide,h⟩
  · exact ⟨1,2,by decide,h⟩
  · exact ⟨1,3,by decide,h⟩
  · exact ⟨1,4,by decide,h⟩
  · exact ⟨0,5,by decide,h⟩
  · exact ⟨0,6,by decide,h⟩
  · exact ⟨0,7,by decide,h⟩

theorem second_zero_collision (a : Fin 8 → R) (h : (repairMatrix a).det=0) :
    ∃ i j : Fin 8, ({i,j} : Edge) ∈ edges₂ ∧ a i=a j := by
  rw [repair_determinant] at h
  simp only [mul_eq_zero,sub_eq_zero] at h
  rcases h with (((((h | h) | h) | h) | h) | h) | h
  · exact ⟨5,2,by decide,h⟩
  · exact ⟨5,1,by decide,h⟩
  · exact ⟨5,3,by decide,h⟩
  · exact ⟨5,4,by decide,h⟩
  · exact ⟨2,0,by decide,h⟩
  · exact ⟨2,6,by decide,h⟩
  · exact ⟨2,7,by decide,h⟩

/-- Simultaneous determinant vanishing forces two distinct collision
hyperplanes. This does not assert any multiple-node stable-lattice result. -/
theorem common_zero_requires_two_edges (a : Fin 8 → R)
    (h₁ : (branchMatrix a).det=0) (h₂ : (repairMatrix a).det=0) :
    ∃ i j r s : Fin 8, ({i,j} : Edge) ∈ edges₁ ∧ ({r,s} : Edge) ∈ edges₂ ∧
      ({i,j} : Edge) ≠ {r,s} ∧ a i=a j ∧ a r=a s := by
  obtain ⟨i,j,he₁,ha⟩ := first_zero_collision a h₁
  obtain ⟨r,s,he₂,hb⟩ := second_zero_collision a h₂
  refine ⟨i,j,r,s,he₁,he₂,?_,ha,hb⟩
  intro he
  exact (Finset.disjoint_left.mp supports_disjoint) (he ▸ he₁) he₂
end ArithCoh.Parshin.PrymBoundary
