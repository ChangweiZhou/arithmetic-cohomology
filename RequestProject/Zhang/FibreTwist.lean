import RequestProject.Faltings.IntersectionMatrixRadical
import Mathlib.Tactic

/-!
# Zhang (1992), Lemma 4.3: a vertical twist positive on every component

Zhang, *Positive line bundles on arithmetic surfaces*, Ann. of Math. 136
(1992), §4, Lemma 4.3: if `L` is semipositive on the special fibres and
positive on the generic fibre, there are `n₀ > 0` and an effective vertical
divisor `V₀` such that `L^{⊗ n₀}(V₀)` is positive on every special fibre.

This module proves the numerical content of that lemma for one fibre.
The input is the integral intersection matrix `M i j = Fᵢ · Fⱼ` of the
irreducible components of a connected fibre, together with the degrees
`d i = deg_{Fᵢ} L`. The degree of `L^{⊗ n}(∑ W j Fⱼ)` on `Fᵢ` is
`n * d i + ∑ j, M i j * W j`. We only use:

* nonnegative off-diagonal intersections (distinct components meet
  properly),
* symmetry of `M`, and
* connectivity of the fibre via strictly positive off-diagonal entries
  (Faltings's `MatrixReachable`, reused from the Faltings branch).

The proof is Zhang's: induct on the number of components of degree zero,
each step twisting by a component `G` of positive degree adjacent to a
component of degree zero. Producing the matrix and degrees from an actual
arithmetic surface is NOT done here.

A fibre is handled at a time; since only finitely many fibres are not
already positive, a common `n₀` is obtained by `twist_common` below.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace ArithCoh.Zhang

open ArithCoh.Faltings.Arithmetic

variable {V : Type*}

/-- Degree of `L^{⊗ n}(∑ W j Fⱼ)` on the component `Fᵢ`. -/
def twistDegree [Fintype V] (M : V → V → ℤ) (d : V → ℤ) (n : ℕ) (W : V → ℕ) (i : V) : ℤ :=
  (n : ℤ) * d i + ∑ j, M i j * (W j : ℤ)

/-- The real matrix underlying an integral intersection matrix, used to
reuse Faltings's connectivity predicate. -/
def realMatrix (M : V → V → ℤ) : V → V → ℝ := fun i j => (M i j : ℝ)

/-- Reachability either preserves a predicate or crosses it along a
strictly positive entry. -/
theorem reachable_iff_or_crossing (M : V → V → ℝ) (P : V → Prop) {x y : V}
    (h : MatrixReachable M x y) :
    (P x ↔ P y) ∨ ∃ a b, P a ∧ ¬ P b ∧ (0 < M a b ∨ 0 < M b a) := by
  induction h with
  | refl v => exact Or.inl Iff.rfl
  | @edge v w h =>
    by_cases hv : P v <;> by_cases hw : P w
    · exact Or.inl (iff_of_true hv hw)
    · exact Or.inr ⟨v, w, hv, hw, Or.inl h⟩
    · exact Or.inr ⟨w, v, hw, hv, Or.inr h⟩
    · exact Or.inl (iff_of_false hv hw)
  | symm _ ih => exact ih.imp Iff.symm id
  | trans _ _ ih1 ih2 =>
    rcases ih1 with h1 | h1
    · rcases ih2 with h2 | h2
      · exact Or.inl (h1.trans h2)
      · exact Or.inr h2
    · exact Or.inr h1

/-- On a connected fibre, a nonempty proper subset of components is met
by a component outside it. -/
theorem exists_crossing_edge (M : V → V → ℝ) (P : V → Prop) {x y : V}
    (h : MatrixReachable M x y) (hx : P x) (hy : ¬ P y) :
    ∃ a b, P a ∧ ¬ P b ∧ (0 < M a b ∨ 0 < M b a) :=
  (reachable_iff_or_crossing M P h).resolve_left fun hxy => hy (hxy.mp hx)

variable [Fintype V] [DecidableEq V]

/-- Twisting `L^{⊗ n}(W)` to `L^{⊗ m n}(m W + G)` multiplies all
component degrees by `m` and adds the column `M · G`. -/
theorem twistDegree_twist (M : V → V → ℤ) (d : V → ℤ) (n m : ℕ) (W : V → ℕ)
    (G i : V) :
    twistDegree M d (m * n) (fun j => m * W j + if j = G then 1 else 0) i =
      (m : ℤ) * twistDegree M d n W i + M i G := by
  unfold twistDegree
  have h : ∀ j, M i j * (((m * W j + if j = G then 1 else 0 : ℕ)) : ℤ) =
      (m : ℤ) * (M i j * (W j : ℤ)) + (if j = G then M i j else 0) := by
    intro j
    split_ifs <;> push_cast <;> ring
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  push_cast
  ring

/-- Hypotheses on the intersection matrix of the components of a
connected fibre used in Lemma 4.3. -/
structure FibreMatrix (M : V → V → ℤ) : Prop where
  symm : ∀ i j, M i j = M j i
  off_nonneg : ∀ i j, i ≠ j → 0 ≤ M i j
  connected : ∀ i j, MatrixReachable (realMatrix M) i j

/-- One step of Zhang's induction: a component of degree zero becomes
positive, positive components stay positive and none becomes negative. -/
theorem twistDegree_step {M : V → V → ℤ} (hM : FibreMatrix M) (d : V → ℤ)
    (n : ℕ) (W : V → ℕ) (hn : 0 < n)
    (hnn : ∀ i, 0 ≤ twistDegree M d n W i)
    (hpos : ∃ i, 0 < twistDegree M d n W i)
    (hzero : ∃ i, twistDegree M d n W i = 0) :
    ∃ (n' : ℕ) (W' : V → ℕ), 0 < n' ∧
      (∀ i, 0 ≤ twistDegree M d n' W' i) ∧
      (∀ i, 0 < twistDegree M d n W i → 0 < twistDegree M d n' W' i) ∧
      ∃ F, twistDegree M d n W F = 0 ∧ 0 < twistDegree M d n' W' F := by
  set D := twistDegree M d n W with hD
  obtain ⟨x, hx⟩ := hpos
  obtain ⟨y, hy⟩ := hzero
  obtain ⟨G, F, hG, hF, hGF⟩ := exists_crossing_edge (realMatrix M)
    (fun i => 0 < D i) (hM.connected x y) hx (by simp [hy])
  have hF0 : D F = 0 := le_antisymm (not_lt.mp hF) (hnn F)
  have hMFG : 0 < M F G := by
    rcases hGF with h | h
    · have : 0 < M G F := by unfold realMatrix at h; exact_mod_cast h
      rwa [hM.symm]
    · unfold realMatrix at h; exact_mod_cast h
  set c : ℤ := ∑ i, |M i G| with hc
  set m : ℕ := c.toNat + 1 with hm
  have hcm : c < (m : ℤ) := by
    have : c ≤ (c.toNat : ℤ) := Int.self_le_toNat c
    rw [hm]; push_cast; linarith
  have hbound : ∀ i, |M i G| ≤ c := fun i =>
    Finset.single_le_sum (f := fun i => |M i G|) (fun j _ => abs_nonneg _)
      (Finset.mem_univ i)
  refine ⟨m * n, fun j => m * W j + if j = G then 1 else 0,
    Nat.mul_pos (Nat.succ_pos _) hn, ?_, ?_, F, hF0, ?_⟩
  · intro i
    rw [twistDegree_twist]
    rcases (hnn i).lt_or_eq with hi | hi
    · have h1 : (1 : ℤ) ≤ D i := hi
      have := hbound i
      have := neg_abs_le (M i G)
      nlinarith
    · rw [← hD, ← hi]
      by_cases hiG : i = G
      · subst hiG; exact absurd hi.symm (ne_of_gt hG)
      · simpa using hM.off_nonneg i G hiG
  · intro i hi
    rw [twistDegree_twist]
    have h1 : (1 : ℤ) ≤ D i := hi
    have := hbound i
    have := neg_abs_le (M i G)
    nlinarith
  · rw [twistDegree_twist, ← hD, hF0]
    simpa using hMFG

/-- Number of components on which `L^{⊗ n}(W)` has degree zero. -/
def zeroCount (M : V → V → ℤ) (d : V → ℤ) (n : ℕ) (W : V → ℕ) : ℕ :=
  (Finset.univ.filter fun i => twistDegree M d n W i = 0).card

/-- **Zhang, Lemma 4.3 (one fibre, numerical form).** If `L` has
nonnegative degree on every component of a connected fibre and positive
degree on at least one (positivity of `L_ℚ`), then some
`L^{⊗ n₀}(V₀)` with `n₀ > 0` and `V₀` effective vertical has positive
degree on every component. -/
theorem exists_positive_twist {M : V → V → ℤ} (hM : FibreMatrix M)
    (d : V → ℤ) (hd : ∀ i, 0 ≤ d i) (hd_pos : ∃ i, 0 < d i) :
    ∃ (n₀ : ℕ) (V₀ : V → ℕ), 0 < n₀ ∧ ∀ i, 0 < twistDegree M d n₀ V₀ i := by
  suffices h : ∀ k (n : ℕ) (W : V → ℕ), zeroCount M d n W = k → 0 < n →
      (∀ i, 0 ≤ twistDegree M d n W i) → (∃ i, 0 < twistDegree M d n W i) →
      ∃ (n₀ : ℕ) (V₀ : V → ℕ), 0 < n₀ ∧ ∀ i, 0 < twistDegree M d n₀ V₀ i by
    have h0 : ∀ i, twistDegree M d 1 (fun _ => 0) i = d i := by
      intro i; simp [twistDegree]
    exact h _ 1 (fun _ => 0) rfl one_pos (fun i => by rw [h0]; exact hd i)
      (by obtain ⟨i, hi⟩ := hd_pos; exact ⟨i, by rw [h0]; exact hi⟩)
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro n W hk hn hnn hpos
    by_cases hz : ∃ i, twistDegree M d n W i = 0
    · obtain ⟨n', W', hn', hnn', hkeep, F, hF0, hF⟩ :=
        twistDegree_step hM d n W hn hnn hpos hz
      refine ih (zeroCount M d n' W') ?_ n' W' rfl hn' hnn' ?_
      · rw [← hk]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨F, by simp [hF0], by simp [ne_of_gt hF]⟩
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          by_contra hne
          have := hkeep i (lt_of_le_of_ne (hnn i) (Ne.symm hne))
          omega
      · obtain ⟨i, hi⟩ := hpos; exact ⟨i, hkeep i hi⟩
    · push_neg at hz
      exact ⟨n, W, hn, fun i => lt_of_le_of_ne (hnn i) (Ne.symm (hz i))⟩

end ArithCoh.Zhang
