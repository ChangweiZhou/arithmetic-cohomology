module

public import RequestProject.Theta.Surface.FaltingsTheorem1System
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Existence of Theorem-1 metric systems from the square identity

Faltings p.395–396: starting from a metric on `λ(RΓ(X, O))`, property (iii) defines the metric on
every `λ(RΓ(X, O(D)))` by building `D` up from `0` one point at a time, and "the resulting metric
does not depend on the order of these operations". This file proves the combinatorial half of that
sentence: **if the square identity holds for every `(D, P, P')`, a system exists** (and it is
unique up to the base value, `IsSystem.unique`).

* `IsClosedCochain a`: `a D P + a (D − P) P' = a D P' + a (D − P') P`.
* **`exists_potential`** (discrete Poincaré lemma on `ℤ^{(X)}`): a closed cochain is exact,
  `φ D = a D P + φ (D − P)`, with `φ 0 = 0`. Proof: on `ℤ^S` for finite `S` by induction on `S`
  (adding a coordinate `x`, integrate along the `x`-line, `lineSum`), uniqueness on `ℤ^S`
  (`potentialOn_unique`), and gluing over the supports.
* **`InsertionData.exists_system`**: the square identity for `insFactor` gives a system with any
  prescribed positive value on `λ(O)`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace ArithCoh.Theta.LambdaLine

variable {X : Type*}

/-- A closed `1`-cochain on the Cayley graph of `ℤ^{(X)}` (edges `D − P → D`). -/
def IsClosedCochain (a : (X →₀ ℤ) → X → ℝ) : Prop :=
  ∀ D P P', a D P + a (subPt D P) P' = a D P' + a (subPt D P') P

/-- `φ` is a potential of `a` on the divisors supported in `S`, for steps in `S`. -/
def IsPotentialOn (a : (X →₀ ℤ) → X → ℝ) (S : Finset X) (φ : (X →₀ ℤ) → ℝ) : Prop :=
  ∀ D P, D.support ⊆ S → P ∈ S → φ D = a D P + φ (subPt D P)

/-- The sum of `a` along the `x`-line from `D` to `D + n x`. -/
def lineSum (a : (X →₀ ℤ) → X → ℝ) (x : X) (D : X →₀ ℤ) : ℤ → ℝ
  | Int.ofNat n => ∑ k ∈ Finset.range n, a (D + Finsupp.single x ((k : ℤ) + 1)) x
  | Int.negSucc n => -∑ k ∈ Finset.range (n + 1), a (D + Finsupp.single x (-(k : ℤ))) x

theorem lineSum_step (a : (X →₀ ℤ) → X → ℝ) (x : X) (D : X →₀ ℤ) (n : ℤ) :
    lineSum a x D n = a (D + Finsupp.single x n) x + lineSum a x D (n - 1) := by
  match n with
  | Int.ofNat 0 =>
    have h : ((Int.ofNat 0 : ℤ) - 1) = Int.negSucc 0 := rfl
    rw [h]
    simp [lineSum]
  | Int.ofNat (m + 1) =>
    have h : ((Int.ofNat (m + 1) : ℤ) - 1) = Int.ofNat m := by
      simp only [Int.ofNat_eq_natCast]; push_cast; ring
    rw [h]
    simp only [lineSum, Finset.sum_range_succ, Int.ofNat_eq_natCast]
    push_cast
    ring
  | Int.negSucc m =>
    have h : ((Int.negSucc m : ℤ) - 1) = Int.negSucc (m + 1) := by omega
    rw [h]
    simp only [lineSum, Finset.sum_range_succ (n := m + 1)]
    have hc : (-((m + 1 : ℕ) : ℤ)) = Int.negSucc m := by omega
    rw [hc]
    ring

/-- Extension of a potential on `ℤ^S` by the coordinate `x`. -/
def extendPot (a : (X →₀ ℤ) → X → ℝ) (x : X) (φ : (X →₀ ℤ) → ℝ) (E : X →₀ ℤ) : ℝ :=
  φ (E - Finsupp.single x (E x)) + lineSum a x (E - Finsupp.single x (E x)) (E x)

theorem extendPot_eq (a : (X →₀ ℤ) → X → ℝ) (x : X) (φ : (X →₀ ℤ) → ℝ) {D : X →₀ ℤ}
    (hD : D x = 0) (n : ℤ) :
    extendPot a x φ (D + Finsupp.single x n) = φ D + lineSum a x D n := by
  have hx : (D + Finsupp.single x n) x = n := by
    rw [Finsupp.add_apply, hD, Finsupp.single_eq_same, zero_add]
  rw [extendPot, hx, add_sub_cancel_right]

theorem subPt_add_single_self (D : X →₀ ℤ) (x : X) (n : ℤ) :
    subPt (D + Finsupp.single x n) x = D + Finsupp.single x (n - 1) := by
  rw [subPt, add_sub_assoc, ← Finsupp.single_sub]

theorem subPt_add_single_comm (D : X →₀ ℤ) (x P : X) (n : ℤ) :
    subPt (D + Finsupp.single x n) P = subPt D P + Finsupp.single x n := by
  simp only [subPt]; abel

/-- Along the `x`-line, `a(D + n x, P) − ψ_D(n) + ψ_{D − P}(n)` is constant. -/
theorem line_shift {a : (X →₀ ℤ) → X → ℝ} (ha : IsClosedCochain a) (x : X) (D : X →₀ ℤ)
    (P : X) (n : ℤ) :
    a (D + Finsupp.single x n) P - lineSum a x D n + lineSum a x (subPt D P) n = a D P := by
  set h : ℤ → ℝ := fun n =>
    a (D + Finsupp.single x n) P - lineSum a x D n + lineSum a x (subPt D P) n
  have hstep : ∀ n, h n = h (n - 1) := by
    intro n
    simp only [h]
    rw [lineSum_step a x D n, lineSum_step a x (subPt D P) n]
    have hc := ha (D + Finsupp.single x n) P x
    rw [subPt_add_single_self, subPt_add_single_comm] at hc
    linarith
  have h0 : h 0 = a D P := by
    simp [h, lineSum]
  change h n = a D P
  rw [← h0]
  induction n using Int.induction_on with
  | zero => rfl
  | succ k ih => rw [hstep, add_sub_cancel_right, ih]
  | pred k ih => rw [← ih, hstep (-(k : ℤ))]

/-- **Induction step**: extending a potential on `ℤ^S` to `ℤ^{S ∪ {x}}`. -/
theorem isPotentialOn_insert [DecidableEq X] {a : (X →₀ ℤ) → X → ℝ} (ha : IsClosedCochain a)
    {S : Finset X} {x : X} (hx : x ∉ S) {φ : (X →₀ ℤ) → ℝ} (hφ : IsPotentialOn a S φ) :
    IsPotentialOn a (insert x S) (extendPot a x φ) := by
  intro E P hE hP
  set D := E - Finsupp.single x (E x)
  have hDx : D x = 0 := by simp [D]
  have hED : E = D + Finsupp.single x (E x) := by simp [D]
  have hDS : D.support ⊆ S := by
    intro y hy
    have hyx : y ≠ x := fun h => (Finsupp.mem_support_iff.1 hy) (h ▸ hDx)
    have hyE : E y ≠ 0 := by
      have := Finsupp.mem_support_iff.1 hy
      simpa [D, Finsupp.single_apply, Ne.symm hyx] using this
    rcases Finset.mem_insert.1 (hE (Finsupp.mem_support_iff.2 hyE)) with h | h
    · exact absurd h hyx
    · exact h
  rw [hED]
  by_cases hPx : P = x
  · subst hPx
    rw [subPt_add_single_self, extendPot_eq a P φ hDx, extendPot_eq a P φ hDx,
      lineSum_step a P D (E P)]
    ring
  · have hP' : P ∈ S := (Finset.mem_insert.1 hP).resolve_left hPx
    have hDPx : (subPt D P) x = 0 := by
      rw [subPt]; simp [hDx, Finsupp.single_apply, hPx]
    rw [subPt_add_single_comm, extendPot_eq a x φ hDx, extendPot_eq a x φ hDPx,
      hφ D P hDS hP']
    have := line_shift ha x D P (E x)
    linarith

theorem exists_potentialOn [DecidableEq X] {a : (X →₀ ℤ) → X → ℝ} (ha : IsClosedCochain a)
    (S : Finset X) : ∃ φ : (X →₀ ℤ) → ℝ, φ 0 = 0 ∧ IsPotentialOn a S φ := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, rfl, fun _ _ _ hP => absurd hP (Finset.notMem_empty _)⟩
  | insert x S hx ih =>
    obtain ⟨φ, h0, hφ⟩ := ih
    refine ⟨extendPot a x φ, ?_, isPotentialOn_insert ha hx hφ⟩
    have := extendPot_eq a x φ (D := 0) rfl 0
    rw [Finsupp.single_zero, add_zero] at this
    rw [this, h0]
    simp [lineSum]

/-- **Uniqueness on `ℤ^S`.** -/
theorem potentialOn_unique [DecidableEq X] {a : (X →₀ ℤ) → X → ℝ} {S : Finset X}
    {φ₁ φ₂ : (X →₀ ℤ) → ℝ} (h₁ : IsPotentialOn a S φ₁) (h₂ : IsPotentialOn a S φ₂)
    (h0 : φ₁ 0 = φ₂ 0) : ∀ D : X →₀ ℤ, D.support ⊆ S → φ₁ D = φ₂ D := by
  set r : (X →₀ ℤ) → ℝ := fun D => φ₁ D - φ₂ D
  have hr : ∀ D P, D.support ⊆ S → P ∈ S → r D = r (subPt D P) := by
    intro D P hD hP
    simp only [r]
    rw [h₁ D P hD hP, h₂ D P hD hP]
    ring
  have hadd : ∀ (D : X →₀ ℤ) (P : X), D.support ⊆ S → P ∈ S →
      ∀ n : ℤ, r (D + Finsupp.single P n) = r D := by
    intro D P hD hP n
    have hsupp : ∀ k : ℤ, (D + Finsupp.single P k).support ⊆ S := fun k =>
      Finsupp.support_add.trans (Finset.union_subset hD
        (Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 hP)))
    induction n using Int.induction_on with
    | zero => simp
    | succ k ih =>
      rw [hr _ P (hsupp _) hP, subPt_add_single_self, add_sub_cancel_right, ih]
    | pred k ih =>
      rw [← ih, hr (D + Finsupp.single P (-(k : ℤ))) P (hsupp _) hP, subPt_add_single_self]
  have key : ∀ D : X →₀ ℤ, D.support ⊆ S → r D = r 0 := by
    intro D
    induction D using Finsupp.induction with
    | zero => intro _; rfl
    | single_add P n D hPD hn ih =>
      intro hS
      have hPS : P ∈ S := hS (by
        rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.notMem_support_iff.1 hPD, add_zero]
        exact hn)
      have hDS : D.support ⊆ S := by
        intro y hy
        refine hS (Finsupp.mem_support_iff.2 ?_)
        have hyP : y ≠ P := fun h => hPD (h ▸ hy)
        rw [Finsupp.add_apply, Finsupp.single_apply, if_neg (Ne.symm hyP), zero_add]
        exact Finsupp.mem_support_iff.1 hy
      rw [add_comm, hadd D P hDS hPS n, ih hDS]
  intro D hD
  have := key D hD
  simp only [r, h0, sub_self] at this
  linarith

/-- **Discrete Poincaré lemma on `ℤ^{(X)}`**: a closed cochain has a potential. -/
theorem exists_potential {a : (X →₀ ℤ) → X → ℝ} (ha : IsClosedCochain a) :
    ∃ φ : (X →₀ ℤ) → ℝ, φ 0 = 0 ∧ ∀ D P, φ D = a D P + φ (subPt D P) := by
  classical
  choose Φ hΦ0 hΦ using fun S : Finset X => exists_potentialOn ha S
  have hmono : ∀ {S T : Finset X}, S ⊆ T → IsPotentialOn a S (Φ T) :=
    fun hST D P hD hP => hΦ _ D P (hD.trans hST) (hST hP)
  refine ⟨fun D => Φ D.support D, hΦ0 ∅, fun D P => ?_⟩
  set T := D.support ∪ (subPt D P).support ∪ {P}
  have h1 : D.support ⊆ T := fun y hy => by simp [T, hy]
  have h2 : (subPt D P).support ⊆ T := fun y hy => by simp [T, hy]
  have hPT : P ∈ T := by simp [T]
  have e1 := potentialOn_unique (hΦ D.support) (hmono h1) ((hΦ0 _).trans (hΦ0 T).symm) D
    subset_rfl
  have e2 := potentialOn_unique (hΦ (subPt D P).support) (hmono h2)
    ((hΦ0 _).trans (hΦ0 T).symm) (subPt D P) subset_rfl
  simp only
  rw [e1, e2]
  exact hΦ T D P h1 hPT

namespace InsertionData

variable {AL AΩ : Type*} [AddCommGroup AL] [Module ℂ AL] [AddCommGroup AΩ] [Module ℂ AΩ]
  (d : InsertionData X AL AΩ)

/-- The square identity for the insertion factors at every `(D, P, P')`. -/
def SquareIdentity : Prop :=
  ∀ D P P', d.insFactor D P * d.insFactor (subPt D P) P' =
    d.insFactor D P' * d.insFactor (subPt D P') P

/-- **Existence in Theorem 1**: if the square identity holds, there is a Theorem-1 metric
system with any prescribed positive metric on `λ(RΓ(X, O))`; it is unique (`IsSystem.eq_of_base`).
Conversely every system forces the square identity (`isSystem_square`). -/
theorem exists_system (hsq : d.SquareIdentity) {c : ℝ} (hc : 0 < c) :
    ∃ ν : (X →₀ ℤ) → ℝ, d.IsSystem ν ∧ ν 0 = c := by
  have ha : IsClosedCochain fun D P => Real.log (d.insFactor D P) := by
    intro D P P'
    have hpos := d.insFactor_pos
    rw [← Real.log_mul (hpos _ _).ne' (hpos _ _).ne', ← Real.log_mul (hpos _ _).ne' (hpos _ _).ne',
      hsq D P P']
  obtain ⟨φ, h0, hφ⟩ := exists_potential ha
  refine ⟨fun D => c * Real.exp (φ D), ⟨fun D => by positivity, fun D P => ?_⟩, by
    simp [h0]⟩
  rw [d.isoAt_iff, hφ D P, Real.exp_add, Real.exp_log (d.insFactor_pos D P)]
  ring

/-- Systems exist iff the square identity holds. -/
theorem exists_system_iff : (∃ ν, d.IsSystem ν) ↔ d.SquareIdentity :=
  ⟨fun ⟨_, hν⟩ D P P' => isSystem_square hν D P P', fun h =>
    (d.exists_system h one_pos).imp fun _ h => h.1⟩

end InsertionData

end ArithCoh.Theta.LambdaLine
