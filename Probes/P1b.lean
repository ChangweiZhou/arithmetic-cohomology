import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.Artinian.Module
import Mathlib.Algebra.Module.Torsion.Basic

/-! P1b: step 1 (a nonzero element kills a finitely generated torsion module) and step 3. -/

open NumberField

section
variable (R : Type*) [CommRing R] [IsDomain R] (M : Type*) [AddCommGroup M] [Module R M]
  [Module.Finite R M]

theorem exists_nonzero_smul_eq_zero (hM : Module.IsTorsion R M) :
    ∃ a : R, a ≠ 0 ∧ ∀ m : M, a • m = 0 := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := M)
  classical
  -- product of annihilators of the generators
  have : ∀ x : s, ∃ a : R, a ≠ 0 ∧ a • (x : M) = 0 := by
    intro x
    obtain ⟨⟨a, ha⟩, h⟩ := @hM (x : M)
    exact ⟨a, nonZeroDivisors.ne_zero ha, h⟩
  choose a ha0 ha using this
  refine ⟨∏ x : s, a x, Finset.prod_ne_zero_iff.mpr fun x _ => ha0 x, fun m => ?_⟩
  have hm : m ∈ Submodule.span R (s : Set M) := by rw [hs]; trivial
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hm
  · intro x hx
    have : (∏ y : s, a y) • x = (∏ y ∈ Finset.univ.erase ⟨x, hx⟩, a y) • (a ⟨x, hx⟩ • x) := by
      rw [← Finset.mul_prod_erase Finset.univ a (Finset.mem_univ ⟨x, hx⟩), mul_comm, mul_smul]
    rw [this, ha ⟨x, hx⟩, smul_zero]
  · simp
  · intro x y _ _ hx hy; rw [smul_add, hx, hy, add_zero]
  · intro c x _ hx; rw [smul_comm, hx, smul_zero]
end
