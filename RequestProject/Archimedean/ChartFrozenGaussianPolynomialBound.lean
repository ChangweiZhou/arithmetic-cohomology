module

public import RequestProject.Archimedean.ChartSourceFrozenHeatKernel

/-! Scale-invariant polynomial absorption for the literal normalized
plane Gaussian. The cubic and linear terms are exactly the orders in the
weighted frozen residual, and produce the half-power time profile. -/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean

theorem chartFrozenHeatGaussian_polynomial_bound {α a β t : ℝ}
    (hα : 0 < α) (ht : 0 < t) (hlo : α ≤ a) (hhi : a ≤ β)
    (N : ℕ) (z : ℂ) :
    (1 + ‖z‖ / Real.sqrt t) ^ N * chartFrozenHeatGaussian a t z ≤
      (2 * β / α * chartHeatGaussianPolynomialConstant α N) *
        chartFrozenHeatGaussian (α / 2) t z := by
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hsq : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt ht.le
  have hr : 0 ≤ ‖z‖ / Real.sqrt t := div_nonneg (norm_nonneg _) hs.le
  have hn : ‖((‖z‖ / Real.sqrt t : ℝ) : ℂ)‖ = ‖z‖ / Real.sqrt t := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
  have hp := chartHeatGaussianPolynomial_absorb hα N
    ((‖z‖ / Real.sqrt t : ℝ) : ℂ)
  rw [hn] at hp
  have he (b : ℝ) : -b * (‖z‖ / Real.sqrt t) ^ 2 = -(b / t) * ‖z‖ ^ 2 := by
    rw [div_pow, hsq]
    ring
  rw [he α, he (α / 2)] at hp
  have ha : 0 < a := hα.trans_le hlo
  have hβ : 0 < β := ha.trans_le hhi
  calc
    _ ≤ (1 + ‖z‖ / Real.sqrt t) ^ N *
        ((β / α) * chartFrozenHeatGaussian α t z) :=
      mul_le_mul_of_nonneg_left (chartFrozenHeatGaussian_mono_bound hα ht hlo hhi z)
        (by positivity)
    _ = (β / (Real.pi * t)) *
        ((1 + ‖z‖ / Real.sqrt t) ^ N * Real.exp (-(α / t) * ‖z‖ ^ 2)) := by
      unfold chartFrozenHeatGaussian
      field_simp [hα.ne', ht.ne', Real.pi_ne_zero] <;> ring
    _ ≤ (β / (Real.pi * t)) * (chartHeatGaussianPolynomialConstant α N *
        Real.exp (-((α / 2) / t) * ‖z‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    _ = _ := by
      unfold chartFrozenHeatGaussian
      field_simp [hα.ne', ht.ne', Real.pi_ne_zero] <;> ring

theorem chartFrozenHeatGaussian_residual_polynomial_bound {α a β t C₀ C₁ C₃ : ℝ}
    (hα : 0 < α) (ht : 0 < t) (hlo : α ≤ a) (hhi : a ≤ β)
    (h₀ : 0 ≤ C₀) (h₁ : 0 ≤ C₁) (h₃ : 0 ≤ C₃) (z : ℂ) :
    (C₀ + C₁ * ‖z‖ / t + C₃ * ‖z‖ ^ 3 / t ^ 2) *
        chartFrozenHeatGaussian a t z ≤
      ((C₀ + C₁ + C₃) * (2 * β / α * chartHeatGaussianPolynomialConstant α 3)) *
        (1 + 1 / Real.sqrt t) * chartFrozenHeatGaussian (α / 2) t z := by
  let u := ‖z‖ / Real.sqrt t
  let p := (1 + u) ^ 3
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hsq : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt ht.le
  have hu : 0 ≤ u := div_nonneg (norm_nonneg _) hs.le
  have hp₀ : 1 ≤ p := by dsimp [p]; nlinarith [sq_nonneg u, pow_nonneg hu 3]
  have hp₁ : u ≤ p := by dsimp [p]; nlinarith [sq_nonneg u, pow_nonneg hu 3]
  have hp₃ : u ^ 3 ≤ p := by
    dsimp [p]
    exact pow_le_pow_left₀ hu (by linarith) 3
  have he₁ : ‖z‖ / t = u / Real.sqrt t := by
    dsimp [u]
    rw [div_div, ← pow_two, hsq]
  have he₃ : ‖z‖ ^ 3 / t ^ 2 = u ^ 3 / Real.sqrt t := by
    dsimp [u]
    rw [div_pow, div_div]
    have hpow : (Real.sqrt t) ^ 3 * Real.sqrt t = t ^ 2 := by
      calc
        _ = ((Real.sqrt t) ^ 2) ^ 2 := by ring
        _ = t ^ 2 := by rw [hsq]
    rw [hpow]
  have hp : C₀ + C₁ * ‖z‖ / t + C₃ * ‖z‖ ^ 3 / t ^ 2 ≤
      (C₀ + (C₁ + C₃) / Real.sqrt t) * p := by
    have h0 := mul_le_mul_of_nonneg_left hp₀ h₀
    have h1 := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hp₁ hs.le) h₁
    have h3 := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hp₃ hs.le) h₃
    rw [mul_div_assoc, he₁, mul_div_assoc, he₃]
    calc
      C₀ + C₁ * (u / Real.sqrt t) + C₃ * (u ^ 3 / Real.sqrt t) ≤
          C₀ * p + C₁ * (p / Real.sqrt t) + C₃ * (p / Real.sqrt t) :=
        add_le_add (add_le_add (by simpa only [mul_one] using h0) h1) h3
      _ = _ := by ring
  have hc : C₀ + (C₁ + C₃) / Real.sqrt t ≤
      (C₀ + C₁ + C₃) * (1 + 1 / Real.sqrt t) := by
    calc
      _ ≤ C₀ + (C₁ + C₃) / Real.sqrt t + (C₁ + C₃ + C₀ / Real.sqrt t) :=
        le_add_of_nonneg_right (by positivity)
      _ = _ := by ring
  let D := 2 * β / α * chartHeatGaussianPolynomialConstant α 3
  have ha : 0 < a := hα.trans_le hlo
  have hβ : 0 < β := ha.trans_le hhi
  have hD : 0 ≤ D := mul_nonneg (by positivity)
    (chartHeatGaussianPolynomialConstant_nonneg hα 3)
  have hg := chartFrozenHeatGaussian_nonneg (half_pos hα) ht z
  calc
    _ ≤ ((C₀ + (C₁ + C₃) / Real.sqrt t) * p) * chartFrozenHeatGaussian a t z :=
      mul_le_mul_of_nonneg_right hp (chartFrozenHeatGaussian_nonneg ha ht z)
    _ = (C₀ + (C₁ + C₃) / Real.sqrt t) * (p * chartFrozenHeatGaussian a t z) := by ring
    _ ≤ (C₀ + (C₁ + C₃) / Real.sqrt t) * (D * chartFrozenHeatGaussian (α / 2) t z) := by
      exact mul_le_mul_of_nonneg_left
        (chartFrozenHeatGaussian_polynomial_bound hα ht hlo hhi 3 z) (by positivity)
    _ ≤ ((C₀ + C₁ + C₃) * (1 + 1 / Real.sqrt t)) *
        (D * chartFrozenHeatGaussian (α / 2) t z) :=
      mul_le_mul_of_nonneg_right hc (mul_nonneg hD hg)
    _ = _ := by dsimp [D]; ring

end ArithCoh.Archimedean
