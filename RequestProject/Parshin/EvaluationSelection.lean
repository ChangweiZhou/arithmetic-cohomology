module
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Tactic.Push
public import Lean.Elab.Tactic.Omega

/-! # Selecting a full-rank tuple of evaluation points

The standard divisor-degree theorem supplies separation by the evaluations on
2g-1 distinct points. Finite-dimensional duality then selects exactly g of them.
The separation assumption is stated independently of the desired selection.
-/
set_option autoImplicit false

@[expose] public section
noncomputable section
namespace ArithCoh.Parshin
open Module

theorem evaluation_span {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (ev : ι → Module.Dual K V)
    (hseparate : ∀ x : V, x ≠ 0 → ∃ i, ev i x ≠ 0) :
    Submodule.span K (Set.range ev) = ⊤ := by
  apply Submodule.span_eq_top_of_ne_zero
  intro x hx
  obtain ⟨i, hi⟩ := hseparate x hx
  exact ⟨ev i, Set.mem_range_self i, hi⟩

/-- Standard canonical-divisor degree bounds the number of distinct zeros.
It implies separation as soon as there are more than 2g-2 given points. -/
theorem evaluation_separates_of_zero_bound {K V ι : Type*} [Field K]
    [AddCommGroup V] [Module K V] [Fintype ι] {g : ℕ}
    (ev : ι → Module.Dual K V)
    (hzeros : ∀ x : V, x ≠ 0 →
      Nat.card {i : ι // ev i x = 0} ≤ 2*g-2)
    (hcount : 2*g-2 < Fintype.card ι) :
    ∀ x : V, x ≠ 0 → ∃ i, ev i x ≠ 0 := by
  classical
  intro x hx
  by_contra h
  push_neg at h
  have hz := hzeros x hx
  have he : {i : ι // ev i x = 0} ≃ ι :=
    { toFun := Subtype.val, invFun := fun i => ⟨i, h i⟩,
      left_inv := fun i => by cases i; rfl, right_inv := fun i => rfl }
  rw [Nat.card_congr he, Nat.card_eq_fintype_card] at hz
  omega

/-- A subset of the given evaluations forms a basis of the dual. Its index
has cardinal g; consequently it gives a g-point full-rank evaluation tuple. -/
theorem select_evaluation_basis {K V ι : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] [Fintype ι]
    (ev : ι → Module.Dual K V)
    (hseparate : ∀ x : V, x ≠ 0 → ∃ i, ev i x ≠ 0) :
    ∃ s : Set ι, Nat.card s = finrank K V ∧
      ∀ x : V, (∀ j ∈ s, ev j x = 0) → x = 0 := by
  classical
  obtain ⟨s, _, _, hs, hi⟩ := exists_linearIndepOn_extension
    (show LinearIndepOn K ev (∅ : Set ι) from by simp)
    (Set.empty_subset (Set.univ : Set ι))
  have hr : Set.range (fun j : s => ev j) = ev '' s := by ext; simp
  have ht : Submodule.span K (Set.range (fun j : s => ev j)) = ⊤ := by
    apply top_unique
    rw [← evaluation_span ev hseparate]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    rw [hr]
    exact hs ⟨i, Set.mem_univ i, rfl⟩
  let B : Basis s K (Module.Dual K V) := Basis.mk hi ht.ge
  refine ⟨s, ?_, ?_⟩
  · rw [Nat.card_eq_fintype_card, ← Module.finrank_eq_card_basis B,
      Subspace.dual_finrank_eq]
  · intro x hx
    by_contra hn
    obtain ⟨i, hi⟩ := hseparate x hn
    have hall : ∀ f ∈ Submodule.span K (Set.range (fun j : s => ev j)), f x = 0 := by
      intro f hf
      induction hf using Submodule.span_induction with
      | mem f hf => obtain ⟨j, rfl⟩ := hf; exact hx j j.property
      | zero => simp
      | add f g _ _ hf hg => simp [hf, hg]
      | smul r f _ hf => simp [hf]
    have hf : ev i ∈ Submodule.span K (Set.range (fun j : s => ev j)) := by rw [ht]; trivial
    exact hi (hall _ hf)
end ArithCoh.Parshin
