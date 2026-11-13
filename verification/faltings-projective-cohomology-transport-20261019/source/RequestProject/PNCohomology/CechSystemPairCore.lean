module

public import RequestProject.PNCohomology.CechSystemCore

/-! Original degree-zero Čech/sections and coefficient-naturality declarations with narrow imports.
Source-only preparation; uncompiled. No positive-degree, finite-model, signed insertion or full S6 claim. -/

@[expose] public section
noncomputable section

universe u v w
namespace ArithCoh.CechSys
open Finset
variable {ι : Type u} [LinearOrder ι] {R : Type w} [CommRing R]
namespace System
variable (S : System.{u,v,w} ι R)

/-- **The differential on a pair** `{i, j}` with `i < j`. -/
theorem d_pair (c : S.Cochain) {i j : ι} (h : i < j) :
    S.d c {i, j} = S.ρ (by simp) (c {j}) - S.ρ (by simp) (c {i}) := by
  have hij : i ∉ ({j} : Finset ι) := by simp [h.ne]
  rw [d_apply, sum_insert hij, sum_singleton]
  have e1 : ({i, j} : Finset ι).erase i = {j} := by
    rw [erase_insert hij]
  have e2 : ({i, j} : Finset ι).erase j = {i} := by
    ext x; simp only [mem_erase, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hx, rfl | rfl⟩
      · rfl
      · exact absurd rfl hx
    · rintro rfl; exact ⟨h.ne, Or.inl rfl⟩
  rw [ρ_congr (S := S) e1 _ (by simp) c, ρ_congr (S := S) e2 _ (by simp) c, e1, e2]
  have s1 : sgn i ({j} : Finset ι) = 1 := by
    unfold sgn; rw [filter_singleton, if_neg (not_lt.2 h.le)]; simp
  have s2 : sgn j ({i} : Finset ι) = -1 := by
    unfold sgn; rw [filter_singleton, if_pos h]; simp
  rw [s1, s2, one_smul, neg_smul, one_smul, sub_eq_add_neg]

end System
end ArithCoh.CechSys
