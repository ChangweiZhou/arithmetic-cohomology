module

public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-! Exact original declaration bodies with narrow imports. Source-only preparation; uncompiled.
This cut preserves the actual cochains, cycles and maps and proves no full S6/signed insertion comparison. -/

@[expose] public section
noncomputable section

namespace ArithCoh.CechSys

open Finset

universe u v w

variable {ι : Type u} [LinearOrder ι]

/-! ### Signs -/

/-- The sign `(-1)^{#{k ∈ I | k < i}}` of inserting `i` into `I`. -/
def sgn (i : ι) (I : Finset ι) : ℤ := (-1) ^ (I.filter (· < i)).card

lemma sgn_mul_self (i : ι) (I : Finset ι) : sgn i I * sgn i I = 1 := by
  unfold sgn
  rw [← pow_add, ← two_mul, pow_mul]
  simp

@[simp] lemma sgn_empty (i : ι) : sgn i (∅ : Finset ι) = 1 := by simp [sgn]

lemma sgn_insert_of_lt {i a : ι} (I : Finset ι) (h : i < a) (hi : i ∉ I) :
    sgn a (insert i I) = -sgn a I := by
  unfold sgn
  rw [filter_insert, if_pos h, card_insert_of_notMem (by simp [hi])]
  ring

lemma sgn_insert_of_gt {i a : ι} (I : Finset ι) (h : a < i) :
    sgn a (insert i I) = sgn a I := by
  unfold sgn
  rw [filter_insert, if_neg (not_lt.2 h.le)]

/-- **The sign rule**: inserting `i` then `a` versus `a` then `i`. -/
theorem sgn_swap {i a : ι} {I : Finset ι} (hia : i ≠ a) (hi : i ∉ I) (ha : a ∉ I) :
    sgn i I * sgn a (insert i I) = -(sgn a I * sgn i (insert a I)) := by
  rcases lt_or_gt_of_ne hia with h | h
  · rw [sgn_insert_of_lt I h hi, sgn_insert_of_gt I h]; ring
  · rw [sgn_insert_of_gt I h, sgn_insert_of_lt I h ha]; ring

/-- The sign rule in the form used for contractions. -/
theorem sgn_swap' {i a : ι} {I : Finset ι} (hia : i ≠ a) (hi : i ∉ I) (ha : a ∉ I) :
    sgn i I * sgn a I = -(sgn a (insert i I) * sgn i (insert a I)) := by
  rcases lt_or_gt_of_ne hia with h | h
  · rw [sgn_insert_of_lt I h hi, sgn_insert_of_gt I h]; ring
  · rw [sgn_insert_of_gt I h, sgn_insert_of_lt I h ha]; ring

/-! ### Systems -/

/-- A **Čech system**: modules indexed by finite subsets of `ι`, with functorial restriction maps
for inclusions. -/
structure System (ι : Type u) (R : Type w) [CommRing R] where
  /-- The module attached to `I`. -/
  M : Finset ι → Type v
  [grp : ∀ I, AddCommGroup (M I)]
  [mod : ∀ I, Module R (M I)]
  /-- Restriction along `I ⊆ J`. -/
  ρ : ∀ {I J : Finset ι}, I ⊆ J → M I →ₗ[R] M J
  ρ_id : ∀ (I : Finset ι) (x : M I), ρ (subset_refl I) x = x
  ρ_comp : ∀ {I J K : Finset ι} (h₁ : I ⊆ J) (h₂ : J ⊆ K) (x : M I),
    ρ h₂ (ρ h₁ x) = ρ (h₁.trans h₂) x

attribute [instance] System.grp System.mod

namespace System

variable {R : Type w} [CommRing R] (S : System.{u, v, w} ι R)

/-- Cochains: arbitrary families `c I ∈ M I`. -/
abbrev Cochain : Type (max u v) := ∀ I, S.M I

variable {S}

omit [LinearOrder ι] in
lemma ρ_congr {I I' J : Finset ι} (h : I = I') (h₁ : I ⊆ J) (h₂ : I' ⊆ J) (c : S.Cochain) :
    S.ρ h₁ (c I) = S.ρ h₂ (c I') := by
  subst h; rfl

omit [LinearOrder ι] in
lemma ρ_eq_of_eq {I J : Finset ι} (h : I = J) (h₁ : I ⊆ J) (c : S.Cochain) :
    S.ρ h₁ (c I) = c J := by
  subst h; exact S.ρ_id _ _

variable (S)

/-- **The alternating Čech differential.** -/
def d : S.Cochain →ₗ[R] S.Cochain where
  toFun c J := ∑ i ∈ J, sgn i (J.erase i) • S.ρ (erase_subset i J) (c (J.erase i))
  map_add' c c' := by
    funext J
    simp only [Pi.add_apply, map_add, smul_add, sum_add_distrib]
  map_smul' r c := by
    funext J
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply, smul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [smul_comm]

lemma d_apply (c : S.Cochain) (J : Finset ι) :
    S.d c J = ∑ i ∈ J, sgn i (J.erase i) • S.ρ (erase_subset i J) (c (J.erase i)) := rfl

/-- **(C1) `d ∘ d = 0`.** -/
theorem d_d (c : S.Cochain) : S.d (S.d c) = 0 := by
  classical
  funext K
  simp only [d_apply, map_sum, map_zsmul, S.ρ_comp, smul_sum, smul_smul, Pi.zero_apply]
  rw [sum_sigma']
  refine sum_involution (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ hp
    simp only [mem_sigma, mem_erase] at hp
    obtain ⟨hi, hji, hj⟩ := hp
    dsimp only
    have hI : (K.erase i).erase j = (K.erase j).erase i := erase_right_comm
    rw [ρ_congr (S := S) hI _ ((erase_subset i _).trans ((erase_subset j K)))]
    rw [← add_smul]
    convert zero_smul ℤ _ using 2
    obtain ⟨I, hIdef⟩ : ∃ I, I = (K.erase j).erase i := ⟨_, rfl⟩
    have hjI : j ∉ I := by simp [hIdef]
    have hiI : i ∉ I := by simp [hIdef]
    have e1 : K.erase i = insert j I := by
      rw [hIdef, ← hI, insert_erase (mem_erase.2 ⟨hji, hj⟩)]
    have e2 : K.erase j = insert i I := by
      rw [hIdef, insert_erase (mem_erase.2 ⟨Ne.symm hji, hi⟩)]
    rw [hI, ← hIdef, e1, e2]
    have := sgn_swap (I := I) hji hjI hiI
    linarith [this]
  · rintro ⟨i, j⟩ hp _ h
    simp only [mem_sigma, mem_erase] at hp
    simp only [Sigma.mk.injEq] at h
    exact hp.2.1 h.1
  · rintro ⟨i, j⟩ hp
    simp only [mem_sigma, mem_erase] at hp ⊢
    exact ⟨hp.2.2, Ne.symm hp.2.1, hp.1⟩
  · rintro ⟨i, j⟩ _
    rfl

/-! ### Cardinality bookkeeping -/

/-- `c` is concentrated on the sets of cardinality `n`. -/
def Conc (n : ℕ) (c : S.Cochain) : Prop := ∀ I : Finset ι, I.card ≠ n → c I = 0

variable {S}

lemma Conc.d {n : ℕ} {c : S.Cochain} (hc : S.Conc n c) : S.Conc (n + 1) (S.d c) := by
  intro J hJ
  rw [d_apply]
  refine sum_eq_zero fun i hi => ?_
  rw [hc, map_zero, smul_zero]
  rw [card_erase_of_mem hi]
  intro h
  apply hJ
  have := card_pos.2 ⟨i, hi⟩
  omega

omit [LinearOrder ι] in
lemma Conc.add {n : ℕ} {c c' : S.Cochain} (hc : S.Conc n c) (hc' : S.Conc n c') :
    S.Conc n (c + c') := fun I hI => by simp [hc I hI, hc' I hI]

omit [LinearOrder ι] in
lemma Conc.sub {n : ℕ} {c c' : S.Cochain} (hc : S.Conc n c) (hc' : S.Conc n c') :
    S.Conc n (c - c') := fun I hI => by simp [hc I hI, hc' I hI]

omit [LinearOrder ι] in
lemma Conc.smul {n : ℕ} {c : S.Cochain} (hc : S.Conc n c) (r : R) : S.Conc n (r • c) :=
  fun I hI => by simp [hc I hI]

omit [LinearOrder ι] in
lemma Conc.sum {n : ℕ} {α : Type*} (s : Finset α) {c : α → S.Cochain}
    (hc : ∀ a ∈ s, S.Conc n (c a)) : S.Conc n (∑ a ∈ s, c a) := fun I hI => by
  rw [Finset.sum_apply]
  exact sum_eq_zero fun a ha => hc a ha I hI


end System
end ArithCoh.CechSys
