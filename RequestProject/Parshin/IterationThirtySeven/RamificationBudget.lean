import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! The exact ramification and weighted different budget from iteration XXXVII.
The semistable elliptic reduction implication and the arithmetic different
formula remain explicit geometric/number-field obligations. -/
set_option autoImplicit false
namespace ArithCoh.Parshin.IterationThirtySeven

theorem sixth_ramification {e : ℕ} (h : 12 ∣ 2 * e) : 6 ∣ e := by
  obtain ⟨m, hm⟩ := h
  exact ⟨m, by omega⟩

theorem different_budget {e d : ℕ} (he : 0 < e) (h6 : 6 ∣ e) (hd : e - 1 ≤ d) :
    5 * e ≤ 6 * d := by
  obtain ⟨m, hm⟩ := h6
  omega

theorem weighted_different_budget {ι : Type*} (s : Finset ι) (e f d : ι → ℕ)
    (he : ∀ w ∈ s, 0 < e w) (h6 : ∀ w ∈ s, 6 ∣ e w)
    (hd : ∀ w ∈ s, e w - 1 ≤ d w) :
    5 * ∑ w ∈ s, f w * e w ≤ 6 * ∑ w ∈ s, f w * d w := by
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro w hw
  have h := Nat.mul_le_mul_left (f w) (different_budget (he w hw) (h6 w hw) (hd w hw))
  simpa [Nat.mul_left_comm, Nat.mul_assoc] using h

theorem normalized_different_budget {ι : Type*} (s : Finset ι) (e f d : ι → ℕ)
    (he : ∀ w ∈ s, 0 < e w) (h6 : ∀ w ∈ s, 6 ∣ e w)
    (hd : ∀ w ∈ s, e w - 1 ≤ d w)
    (hdegree : 0 < ∑ w ∈ s, f w * e w) :
    (5 / 6 : ℝ) ≤ (∑ w ∈ s, (f w : ℝ) * d w) /
      (∑ w ∈ s, (f w : ℝ) * e w) := by
  have h := weighted_different_budget s e f d he h6 hd
  have hr : (5 : ℝ) * (∑ w ∈ s, (f w : ℝ) * e w) ≤
      6 * (∑ w ∈ s, (f w : ℝ) * d w) := by exact_mod_cast h
  have hp : 0 < ∑ w ∈ s, (f w : ℝ) * e w := by exact_mod_cast hdegree
  apply (le_div_iff₀ hp).mpr
  linarith

theorem normalized_discriminant_log_lower {ι : Type*} (s : Finset ι) (e f d : ι → ℕ)
    (he : ∀ w ∈ s, 0 < e w) (h6 : ∀ w ∈ s, 6 ∣ e w)
    (hd : ∀ w ∈ s, e w - 1 ≤ d w)
    (hdegree : 0 < ∑ w ∈ s, f w * e w) {p rootDiscriminant : ℝ}
    (hp : 1 ≤ p)
    (hlocal : (∑ w ∈ s, (f w : ℝ) * d w) /
      (∑ w ∈ s, (f w : ℝ) * e w) * Real.log p ≤ rootDiscriminant) :
    (5 / 6) * Real.log p ≤ rootDiscriminant := by
  exact (mul_le_mul_of_nonneg_right (normalized_different_budget s e f d he h6 hd hdegree)
    (Real.log_nonneg hp)).trans hlocal

end ArithCoh.Parshin.IterationThirtySeven
