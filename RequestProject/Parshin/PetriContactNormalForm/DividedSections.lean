import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.Tactic
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PetriContactNormalForm
variable {R F : Type*} [CommRing R] [AddCommGroup F] [Module R F]

def sectionScaling (s : R) : F →ₗ[R] F where
  toFun t := s • t
  map_add' := smul_add s
  map_smul' r t := by
    change s • (r • t) = r • (s • t)
    exact smul_comm s r t

/-- Reduction in the actual module quotient, not fibrewise point evaluation. -/
def sectionReduction (s : R) : F →ₗ[R] (F ⧸ LinearMap.range (sectionScaling s)) :=
  (LinearMap.range (sectionScaling s)).mkQ

theorem divided_section_exists_iff (s : R) (p : F) :
    sectionReduction s p=0 ↔ ∃ t : F, s • t=p := by
  rw [sectionReduction, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    LinearMap.mem_range]
  rfl

/-- Actual regularity of multiplication gives unique module-level division.
Identification of geometric sheaf reduction with this quotient is separate. -/
theorem divided_section_exists_unique (s : R) (p : F)
    (hs : Function.Injective (fun t : F => s • t))
    (hp : sectionReduction s p=0) : ∃! t : F, s • t=p := by
  obtain ⟨t,ht⟩ := (divided_section_exists_iff s p).mp hp
  exact ⟨t,ht,fun y hy => hs (hy.trans ht.symm)⟩

theorem divided_section_domain [IsDomain R] [Module.IsTorsionFree R F]
    (s : R) (hs : s≠0) (p : F) (hp : sectionReduction s p=0) :
    ∃! t : F, s • t=p :=
  divided_section_exists_unique s p (smul_right_injective F hs) hp
end ArithCoh.Parshin.PetriContactNormalForm
