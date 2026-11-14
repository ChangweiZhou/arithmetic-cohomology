module
public import RequestProject.Jorgenson.Degeneration.SpinCylinderSeparatedPowerIntegral

/-! Arbitrary-order small-time suppression of the actual separated cylinder Gaussian. -/
@[expose] public noncomputable section
namespace ArithCoh.Jorgenson.Degeneration.Spin

private theorem exp_neg_le_factorial_inverse (m : ℕ) {x : ℝ} (hx : 0 < x) :
    Real.exp (-x) ≤ (m.factorial : ℝ) / x ^ m := by
  have hs : HasSum (fun n : ℕ => x ^ n / n.factorial) (Real.exp x) := by
    simpa only [← Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp x
  have he := hs.summable.le_tsum m (fun n _ => by positivity : ∀ n : ℕ, n ≠ m → 0 ≤ x ^ n / (n.factorial : ℝ))
  rw [hs.tsum_eq] at he
  calc
    _ = 1 / Real.exp x := by rw [Real.exp_neg,one_div]
    _ ≤ 1 / (x ^ m / (m.factorial : ℝ)) := one_div_le_one_div_of_le (by positivity) he
    _ = _ := by field_simp

theorem inverse_fourth_exp_neg_div_le_power (n : ℕ) {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    (1 / t ^ 4) * Real.exp (-c / t) ≤
      (((n + 4).factorial : ℝ) / c ^ (n + 4)) * t ^ n := by
  have hh := mul_le_mul_of_nonneg_left (exp_neg_le_factorial_inverse (n + 4) (div_pos hc ht))
    (by positivity : 0 ≤ 1 / t ^ 4)
  rw [← neg_div] at hh
  apply hh.trans_eq
  rw [div_pow,pow_add t n 4]
  field_simp

def cylinderSeparatedOrderConstant (n : ℕ) (W d : ℝ) : ℝ :=
  cylinderGaussianPolynomialConstant W * (((n + 4).factorial : ℝ) / (d ^ 2 / 16) ^ (n + 4))

theorem cylinderSeparatedGaussianConstant_all_orders (n : ℕ) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (W : ℝ) {d : ℝ} (hd : 0 < d) :
    cylinderMovingGaussianConstant W t * Real.exp (-d ^ 2 / (16 * t)) ≤
      cylinderSeparatedOrderConstant n W d * t ^ n := by
  have hc := cylinderMovingGaussianConstant_small_time ht ht1 W
  have htail := inverse_fourth_exp_neg_div_le_power n
    (div_pos (sq_pos_of_pos hd) (by norm_num : (0 : ℝ) < 16)) ht
  have he : -(d ^ 2 / 16) / t = -d ^ 2 / (16 * t) := by ring
  rw [he] at htail
  calc
    _ ≤ (cylinderGaussianPolynomialConstant W / t ^ 4) * Real.exp (-d ^ 2 / (16 * t)) :=
      mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le
    _ = cylinderGaussianPolynomialConstant W * ((1 / t ^ 4) * Real.exp (-d ^ 2 / (16 * t))) := by ring
    _ ≤ cylinderGaussianPolynomialConstant W *
        ((((n + 4).factorial : ℝ) / (d ^ 2 / 16) ^ (n + 4)) * t ^ n) :=
      mul_le_mul_of_nonneg_left htail (cylinderGaussianPolynomialConstant_nonneg W)
    _ = _ := by unfold cylinderSeparatedOrderConstant; ring

end ArithCoh.Jorgenson.Degeneration.Spin
