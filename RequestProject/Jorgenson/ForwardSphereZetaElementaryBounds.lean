module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

/-!
# Elementary estimates for the round-sphere spectral zeta

Two families of inequalities feed the analytic continuation of

  ζ_S²(s) = ∑_{l≥1} (2l+1) (l(l+1))^{-s}.

* Even exponential Taylor remainders:
    ‖e^x + e^{-x} - 2 - x²‖ ≤ 2‖x‖⁴ e^{‖x‖},
    ‖e^y + e^{-y} - 2‖ ≤ 2‖y‖² e^{‖y‖}.
* The second-order comparison between the actual spectral
  logarithm L = log(1+1/l) and the product 1/(l(l+1)):
    |x²/(1+x) - log(1+x)²| ≤ 8 x⁴  for 0 < x ≤ 1.

These are unconditional inequalities; no zeta value or
continuation property is assumed.
-/

@[expose] public noncomputable section

open Finset

namespace ArithCoh.Jorgenson.ForwardSphere

/-- Fourth-order exponential Taylor remainder with an explicit
global constant (Mathlib's `norm_exp_sub_sum_le_norm_mul_exp`). -/
theorem sphere_exp_taylor_four (x : ℂ) :
    ‖Complex.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6)‖ ≤
      ‖x‖ ^ 4 * Real.exp ‖x‖ := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp x 4
  have hs : (∑ m ∈ range 4, x ^ m / (m.factorial : ℂ)) =
      1 + x + x ^ 2 / 2 + x ^ 3 / 6 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rwa [hs] at h

/-- Second-order exponential Taylor remainder. -/
theorem sphere_exp_taylor_two (x : ℂ) :
    ‖Complex.exp x - (1 + x)‖ ≤ ‖x‖ ^ 2 * Real.exp ‖x‖ := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp x 2
  have hs : (∑ m ∈ range 2, x ^ m / (m.factorial : ℂ)) = 1 + x := by
    simp [Finset.sum_range_succ]
  rwa [hs] at h

/-- Even fourth-order remainder: the cubic and linear terms cancel. -/
theorem sphere_exp_even_remainder_four (x : ℂ) :
    ‖Complex.exp x + Complex.exp (-x) - 2 - x ^ 2‖ ≤
      2 * (‖x‖ ^ 4 * Real.exp ‖x‖) := by
  have h1 := sphere_exp_taylor_four x
  have h2 := sphere_exp_taylor_four (-x)
  rw [norm_neg] at h2
  have hsplit : Complex.exp x + Complex.exp (-x) - 2 - x ^ 2 =
      (Complex.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6)) +
        (Complex.exp (-x) - (1 + -x + (-x) ^ 2 / 2 + (-x) ^ 3 / 6)) := by
    ring
  rw [hsplit]
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ ‖x‖ ^ 4 * Real.exp ‖x‖ + ‖x‖ ^ 4 * Real.exp ‖x‖ := add_le_add h1 h2
    _ = 2 * (‖x‖ ^ 4 * Real.exp ‖x‖) := by ring

/-- Even second-order remainder. -/
theorem sphere_exp_even_remainder_two (y : ℂ) :
    ‖Complex.exp y + Complex.exp (-y) - 2‖ ≤
      2 * (‖y‖ ^ 2 * Real.exp ‖y‖) := by
  have h1 := sphere_exp_taylor_two y
  have h2 := sphere_exp_taylor_two (-y)
  rw [norm_neg] at h2
  have hsplit : Complex.exp y + Complex.exp (-y) - 2 =
      (Complex.exp y - (1 + y)) + (Complex.exp (-y) - (1 + -y)) := by
    ring
  rw [hsplit]
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ ‖y‖ ^ 2 * Real.exp ‖y‖ + ‖y‖ ^ 2 * Real.exp ‖y‖ := add_le_add h1 h2
    _ = 2 * (‖y‖ ^ 2 * Real.exp ‖y‖) := by ring

/-- `0 ≤ log(1+x) ≤ x` for `0 ≤ x`. -/
theorem sphere_log_one_add_bounds (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ Real.log (1 + x) ∧ Real.log (1 + x) ≤ x := by
  refine ⟨Real.log_nonneg (by linarith), ?_⟩
  have h := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + x)
  linarith

/-- Third-order Taylor control of `log(1+x)` for `0 ≤ x ≤ 1/2`. -/
theorem sphere_log_one_add_taylor (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    |Real.log (1 + x) - (x - x ^ 2 / 2 + x ^ 3 / 3)| ≤ 2 * x ^ 4 := by
  have habs : |(-x)| < 1 := by
    rw [abs_neg, abs_of_nonneg hx0]
    linarith
  have h := Real.abs_log_sub_add_sum_range_le habs 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, abs_neg,
    abs_of_nonneg hx0, sub_neg_eq_add] at h
  have hden : x ^ (3 + 1) / (1 - x) ≤ 2 * x ^ 4 := by
    rw [div_le_iff₀ (by linarith)]
    have h4 : 0 ≤ x ^ 4 := by positivity
    norm_num
    nlinarith
  have heq : Real.log (1 + x) - (x - x ^ 2 / 2 + x ^ 3 / 3) =
      0 + (-x) ^ (0 + 1) / ((0 : ℕ) + 1) + (-x) ^ (1 + 1) / ((1 : ℕ) + 1) +
        (-x) ^ (2 + 1) / ((2 : ℕ) + 1) + Real.log (1 + x) := by
    push_cast
    ring
  rw [heq, add_comm 1 x]
  rw [add_comm 1 x] at h
  exact h.trans hden

/-- Second-order comparison between the spectral product and the
square of the spectral logarithm, for `0 < x ≤ 1`. -/
theorem sphere_log_sq_vs_product (x : ℝ) (hx0 : 0 < x) (hx1 : x ≤ 1) :
    |x ^ 2 / (1 + x) - Real.log (1 + x) ^ 2| ≤ 8 * x ^ 4 := by
  obtain ⟨hL0, hLx⟩ := sphere_log_one_add_bounds x hx0.le
  set L := Real.log (1 + x) with hL
  have hq0 : 0 ≤ x ^ 2 / (1 + x) := by positivity
  have hqx : x ^ 2 / (1 + x) ≤ x ^ 2 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [sq_nonneg x]
  have hL2 : L ^ 2 ≤ x ^ 2 := by nlinarith
  by_cases hsmall : x ≤ 1 / 2
  · have hT := sphere_log_one_add_taylor x hx0.le hsmall
    rw [← hL] at hT
    set P := x - x ^ 2 / 2 + x ^ 3 / 3 with hP
    have hx4 : 0 ≤ x ^ 4 := by positivity
    have hP0 : 0 ≤ P := by rw [hP]; nlinarith
    have hPx : P ≤ x := by rw [hP]; nlinarith
    have hsum : |L + P| ≤ 1 := by
      rw [abs_of_nonneg (by linarith)]
      linarith
    have hprod : |(L - P) * (L + P)| ≤ 2 * x ^ 4 := by
      rw [abs_mul]
      calc |L - P| * |L + P| ≤ 2 * x ^ 4 * 1 :=
            mul_le_mul hT hsum (abs_nonneg _) (by positivity)
        _ = 2 * x ^ 4 := by ring
    have hq : x ^ 2 / (1 + x) = x ^ 2 - x ^ 3 + x ^ 4 / (1 + x) := by
      field_simp
      ring
    have hq4 : 0 ≤ x ^ 4 / (1 + x) := by positivity
    have hq4' : x ^ 4 / (1 + x) ≤ x ^ 4 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have hx5 : x ^ 5 ≤ x ^ 4 := by
      have : x ^ 5 = x ^ 4 * x := by ring
      rw [this]
      nlinarith
    have hx6 : x ^ 6 ≤ x ^ 4 := by
      have : x ^ 6 = x ^ 4 * x ^ 2 := by ring
      rw [this]
      nlinarith [sq_nonneg x]
    have hx5' : 0 ≤ x ^ 5 := by positivity
    have hx6' : 0 ≤ x ^ 6 := by positivity
    have hmain : |x ^ 2 / (1 + x) - P ^ 2| ≤ 3 * x ^ 4 := by
      have hexp : x ^ 2 / (1 + x) - P ^ 2 =
          x ^ 4 / (1 + x) - 11 / 12 * x ^ 4 + x ^ 5 / 3 - x ^ 6 / 9 := by
        rw [hq, hP]
        ring
      rw [hexp, abs_le]
      constructor <;> linarith
    have hsplit : x ^ 2 / (1 + x) - L ^ 2 =
        (x ^ 2 / (1 + x) - P ^ 2) - (L - P) * (L + P) := by ring
    rw [hsplit]
    calc _ ≤ |x ^ 2 / (1 + x) - P ^ 2| + |(L - P) * (L + P)| := abs_sub _ _
      _ ≤ 3 * x ^ 4 + 2 * x ^ 4 := add_le_add hmain hprod
      _ ≤ 8 * x ^ 4 := by linarith
  · push_neg at hsmall
    have hxx : 1 / 4 < x ^ 2 := by nlinarith
    have hx2 : x ^ 2 ≤ 8 * x ^ 4 := by
      have : x ^ 4 = x ^ 2 * x ^ 2 := by ring
      rw [this]
      nlinarith
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg L]

end ArithCoh.Jorgenson.ForwardSphere
