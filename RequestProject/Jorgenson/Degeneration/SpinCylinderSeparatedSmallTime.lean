module
public import RequestProject.Jorgenson.Degeneration.SpinCylinderSmallTimeGaussianBound

/-! Quantitative small-time suppression of the SAME original model kernel
between separated collar supports, with an explicit length-independent bound. -/
@[expose] public noncomputable section
namespace ArithCoh.Jorgenson.Degeneration.Spin
open Cylinder

private theorem exp_neg_le_sixth_inverse {x : ℝ} (hx : 0 < x) : Real.exp (-x) ≤ 720 / x ^ 6 := by
  have hs : HasSum (fun n : ℕ => x ^ n / n.factorial) (Real.exp x) := by
    simpa only [← Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp x
  have he := hs.summable.le_tsum 6 (fun n _ => by positivity : ∀ n : ℕ, n ≠ 6 → 0 ≤ x ^ n / (n.factorial : ℝ))
  rw [hs.tsum_eq] at he
  norm_num only [Nat.factorial] at he
  calc
    _ = 1 / Real.exp x := by rw [Real.exp_neg,one_div]
    _ ≤ 1 / (x ^ 6 / 720) := one_div_le_one_div_of_le (by positivity) he
    _ = _ := by field_simp

theorem inverse_fourth_exp_neg_div_le_square {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    (1 / t ^ 4) * Real.exp (-c / t) ≤ (720 / c ^ 6) * t ^ 2 := by
  have hh := mul_le_mul_of_nonneg_left (exp_neg_le_sixth_inverse (div_pos hc ht))
    (by positivity : 0 ≤ 1 / t ^ 4)
  rw [← neg_div] at hh
  apply hh.trans_eq
  field_simp

def cylinderSeparatedPowerConstant (W d : ℝ) : ℝ :=
  cylinderGaussianPolynomialConstant W * (720 / (d ^ 2 / 16) ^ 6)

theorem cylinderHeatKernelSeries_separated_small_time (ℓ : ℝ) (hℓ : ℓ ≠ 0)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) {W d : ℝ} (hW : 0 ≤ W) (hd : 0 < d)
    (p q : CylinderCoordinates) (hp : |warp ℓ p.1| ≤ W) (hq : |warp ℓ q.1| ≤ W)
    (hsep : d ≤ |q.1 - p.1|) :
    ‖cylinderHeatKernelSeries ℓ hℓ ht p q‖ ≤ cylinderSeparatedPowerConstant W d * t ^ 2 := by
  have hs := cylinderHeatKernelSeries_separated_gaussian ℓ hℓ ht hW hd.le p q hp hq hsep
  have hc := cylinderMovingGaussianConstant_small_time ht ht1 W
  have htail := inverse_fourth_exp_neg_div_le_square (div_pos (sq_pos_of_pos hd) (by norm_num : (0 : ℝ) < 16)) ht
  have he : -(d ^ 2 / 16) / t = -d ^ 2 / (16 * t) := by ring
  rw [he] at htail
  calc
    _ ≤ (cylinderGaussianPolynomialConstant W / t ^ 4) * Real.exp (-d ^ 2 / (16 * t)) :=
      hs.trans (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le)
    _ = cylinderGaussianPolynomialConstant W * ((1 / t ^ 4) * Real.exp (-d ^ 2 / (16 * t))) := by ring
    _ ≤ cylinderGaussianPolynomialConstant W * ((720 / (d ^ 2 / 16) ^ 6) * t ^ 2) :=
      mul_le_mul_of_nonneg_left htail (cylinderGaussianPolynomialConstant_nonneg W)
    _ = _ := by unfold cylinderSeparatedPowerConstant; ring

theorem physicalCylinderHeatKernel_separated_small_time (ℓ : ℝ) (hℓ : ℓ ≠ 0)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) {W d : ℝ} (hW : 0 ≤ W) (hd : 0 < d)
    (p q : CylinderCoordinates) (hp : |warp ℓ p.1| ≤ W) (hq : |warp ℓ q.1| ≤ W)
    (hsep : d ≤ |q.1 - p.1|) :
    ‖physicalCylinderHeatKernel ℓ hℓ ht p q‖ ≤ (cylinderSeparatedPowerConstant W d * t ^ 2) / (2 * Real.pi) := by
  rw [physicalCylinderHeatKernel,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (mul_pos (by norm_num) Real.pi_pos)]
  exact div_le_div_of_nonneg_right (cylinderHeatKernelSeries_separated_small_time ℓ hℓ ht ht1 hW hd p q hp hq hsep)
    (mul_pos (by norm_num) Real.pi_pos).le

end ArithCoh.Jorgenson.Degeneration.Spin
