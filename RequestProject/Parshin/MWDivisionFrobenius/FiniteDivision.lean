import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
namespace ArithCoh.Parshin.MWDivisionFrobenius.Division
variable {G : Type*} [AddCommGroup G] [AddGroup.FG G]

def multiples (m : ℕ) : Submodule ℤ G := (m • (LinearMap.id : G →ₗ[ℤ] G)).range

/-- Genuine finiteness of Gamma/m Gamma from finite generation. -/
theorem quotient_finite (m : ℕ) (hm : 0<m) : Finite (G ⧸ multiples (G:=G) m) := by
  let Q := G ⧸ multiples (G:=G) m
  haveI : AddGroup.FG Q := AddGroup.fg_of_surjective
    (f := (multiples (G:=G) m).mkQ.toAddMonoidHom) (multiples (G:=G) m).mkQ_surjective
  apply AddCommGroup.finite_of_fg_torsion
  intro q
  apply isOfFinAddOrder_iff_nsmul_eq_zero.mpr
  refine ⟨m,hm,?_⟩
  obtain ⟨P,rfl⟩ := (multiples (G:=G) m).mkQ_surjective q
  rw [← map_nsmul]
  apply (Submodule.Quotient.mk_eq_zero (multiples (G:=G) m)).mpr
  exact ⟨P,rfl⟩

/-- Actual finite coset representatives, with Q in the same group as P. -/
theorem finite_division_representatives (m : ℕ) (hm : 0<m) :
    ∃ reps : Finset G, ∀ P : G, ∃ R ∈ reps, ∃ Q : G, P=m • Q+R := by
  classical
  let N := multiples (G:=G) m
  letI := quotient_finite (G:=G) m hm
  letI : Fintype (G ⧸ N) := Fintype.ofFinite _
  let representative : G ⧸ N → G := fun q => Classical.choose (N.mkQ_surjective q)
  have hreps (q : G ⧸ N) : N.mkQ (representative q)=q := Classical.choose_spec (N.mkQ_surjective q)
  refine ⟨Finset.univ.image representative,?_⟩
  intro P
  refine ⟨representative (N.mkQ P),Finset.mem_image.mpr ⟨N.mkQ P,Finset.mem_univ _,rfl⟩,?_⟩
  have hzero : N.mkQ (P-representative (N.mkQ P))=0 := by rw [map_sub,hreps,sub_self]
  have hmem : P-representative (N.mkQ P) ∈ N := (Submodule.Quotient.mk_eq_zero N).mp hzero
  obtain ⟨Q,hQ⟩ := hmem
  refine ⟨Q,?_⟩
  change m • Q=P-representative (N.mkQ P) at hQ
  rw [hQ]
  abel
end ArithCoh.Parshin.MWDivisionFrobenius.Division
