module
public import RequestProject.Jorgenson.Degeneration.SpinRadialCenteredCutoff

/-! Uniform translated-cutoff constants and the actual hyperbolic warp
comparison at moving collar points. -/
@[expose] public noncomputable section
namespace ArithCoh.Jorgenson.Degeneration.Spin
open Cylinder

theorem cosh_moving_window (a : ℝ) : Real.cosh (|a| + 2) ≤ Real.exp 2 * Real.cosh a := by
  rw [Real.cosh_add]
  calc
    _ ≤ Real.cosh |a| * Real.cosh 2 + Real.cosh |a| * Real.sinh 2 :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right (Real.sinh_lt_cosh |a|).le
        (Real.sinh_nonneg_iff.mpr (by norm_num)))
    _ = _ := by rw [← mul_add,Real.cosh_add_sinh,Real.cosh_abs,mul_comm]

theorem warp_moving_window_sq (ℓ a : ℝ) :
    warp ℓ (|a| + 2) ^ 2 ≤ Real.exp 4 * warp ℓ a ^ 2 := by
  have hs := (sq_le_sq₀ (Real.cosh_pos (|a| + 2)).le
    (mul_nonneg (Real.exp_pos 2).le (Real.cosh_pos a).le)).mpr (cosh_moving_window a)
  have he : (Real.exp 2) ^ 2 = Real.exp 4 := by rw [pow_two,← Real.exp_add]; norm_num
  calc
    _ = ℓ ^ 2 * Real.cosh (|a| + 2) ^ 2 := by unfold warp; ring
    _ ≤ ℓ ^ 2 * (Real.exp 2 * Real.cosh a) ^ 2 := mul_le_mul_of_nonneg_left hs (sq_nonneg ℓ)
    _ = _ := by unfold warp; rw [mul_pow,he]; ring

def radialMovingHeatConstant (t : ℝ) : ℝ :=
  (Real.exp (-1) / t) ^ 2 + 2 * radialCutoffDerivativeBound ^ 2 * (Real.exp (-1) / t + 1 / 2)

def radialMovingPointConstant (t : ℝ) : ℝ :=
  4 * (6 * radialMovingHeatConstant t + 2 * (Real.exp (-1) / t) * (radialMovingHeatConstant t + 1) +
    radialCutoffDerivativeBound ^ 2 * (Real.exp (-1) / t + 1 / 2))

theorem radialCenteredCutoff_heat_constant_bound (a : ℝ) {t : ℝ} (ht : 0 < t) :
    radialCutoffHeatConstant (radialCenteredCutoff a) t ≤ radialMovingHeatConstant t := by
  have hd := (sq_le_sq₀ (norm_nonneg _) radialCutoffDerivativeBound_nonneg).mpr (radialCenteredCutoff_deriv_bound a)
  have hh := mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ 2 * (Real.exp (-1) / t + 1 / 2))
  unfold radialCutoffHeatConstant radialMovingHeatConstant
  nlinarith only [hh]

theorem radialCenteredCutoff_point_constant_bound (a : ℝ) {t : ℝ} (ht : 0 < t) :
    radialCutoffPointConstant (radialCenteredCutoff a) t ≤ radialMovingPointConstant t := by
  have hc := radialCenteredCutoff_heat_constant_bound a ht
  have hd := (sq_le_sq₀ (norm_nonneg _) radialCutoffDerivativeBound_nonneg).mpr (radialCenteredCutoff_deriv_bound a)
  have hf := mul_le_mul_of_nonneg_left (add_le_add_right hc 1) (by positivity : 0 ≤ 2 * (Real.exp (-1) / t))
  have he := mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ Real.exp (-1) / t + 1 / 2)
  unfold radialCutoffPointConstant radialMovingPointConstant
  nlinarith only [hc,hf,he]

theorem radialMovingPointConstant_nonneg {t : ℝ} (ht : 0 < t) : 0 ≤ radialMovingPointConstant t :=
  (radialCutoffPointConstant_nonneg (radialCenteredCutoff 0) ht).trans
    (radialCenteredCutoff_point_constant_bound 0 ht)

end ArithCoh.Jorgenson.Degeneration.Spin
