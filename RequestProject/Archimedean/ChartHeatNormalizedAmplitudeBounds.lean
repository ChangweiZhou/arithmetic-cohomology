module

public import RequestProject.Archimedean.ChartHeatNormalizedDiagonalJets
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! Algebraic bounds for the actual normalized amplitude jets. The entries
are literal first and second derivatives of the metric functions. -/

@[expose] public noncomputable section

open Set

namespace ArithCoh.Archimedean

theorem chartHeatNormalizedAmplitudeJets_norm_le {A H : ℂ → ℝ} {x : ℂ}
    {M v : ℝ} (hM : 1 ≤ M) (hv : v ∈ Icc (0 : ℝ) 1)
    (ha : |A x| ≤ M) (hda : ‖fderiv ℝ A x‖ ≤ M)
    (hdda : ‖fderiv ℝ (fderiv ℝ A) x‖ ≤ M)
    (hd : ‖chartHeatLogMetricDerivative H x‖ ≤ M)
    (hdd : ‖fderiv ℝ (chartHeatLogMetricDerivative H) x‖ ≤ M) (r : ℂ) :
    ‖chartHeatNormalizedAmplitudeLinearJet A H x v r‖ ≤
        2 * M ^ 2 * (1 + ‖r‖) ^ 3 ∧
      ‖chartHeatNormalizedAmplitudeQuadraticJet A H x v r‖ ≤
        2 * M ^ 2 * (1 + ‖r‖) ^ 4 := by
  let p := 1 + ‖r‖
  have hM0 : 0 ≤ M := by linarith
  have hr : 0 ≤ ‖r‖ := norm_nonneg r
  have hp : 1 ≤ p := by dsimp [p]; linarith
  have hp0 : 0 ≤ p := by linarith
  have hrp : ‖r‖ ≤ p := by dsimp [p]; linarith
  have hpp3 : p ≤ p ^ 3 := by
    simpa only [pow_one] using pow_le_pow_right₀ hp (show 1 ≤ (3 : ℕ) by decide)
  have hpp4 : p ^ 2 ≤ p ^ 4 := pow_le_pow_right₀ hp (by decide)
  have hP : |(-1 + A x * (1 - v) * ‖r‖ ^ 2)| ≤ M * p ^ 2 := by
    have huv : |1 - v| ≤ 1 := by rw [abs_of_nonneg (by linarith [hv.2])]; linarith [hv.1]
    calc
      _ ≤ 1 + |A x| * |1 - v| * ‖r‖ ^ 2 := by
        calc
          _ ≤ |(-1 : ℝ)| + |A x * (1 - v) * ‖r‖ ^ 2| :=
            abs_add_le _ _
          _ = _ := by
            rw [abs_neg, abs_one, abs_mul, abs_mul, abs_pow, abs_of_nonneg hr]
      _ ≤ 1 + M * 1 * ‖r‖ ^ 2 := by gcongr
      _ ≤ _ := by
        dsimp [p]
        nlinarith [mul_nonneg hM0 hr]
  have hAr : |fderiv ℝ A x r| ≤ M * ‖r‖ := by
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ A x).le_opNorm r).trans (mul_le_mul_of_nonneg_right hda hr)
  have hA₂r : |fderiv ℝ (fderiv ℝ A) x r r| ≤ M * ‖r‖ ^ 2 := by
    rw [← Real.norm_eq_abs]
    calc
      _ ≤ ‖fderiv ℝ (fderiv ℝ A) x r‖ * ‖r‖ :=
        (fderiv ℝ (fderiv ℝ A) x r).le_opNorm r
      _ ≤ (‖fderiv ℝ (fderiv ℝ A) x‖ * ‖r‖) * ‖r‖ :=
        mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ A) x).le_opNorm r) hr
      _ ≤ (M * ‖r‖) * ‖r‖ := by gcongr
      _ = _ := by ring
  have hDr : ‖fderiv ℝ (chartHeatLogMetricDerivative H) x r‖ ≤ M * ‖r‖ :=
    ((fderiv ℝ (chartHeatLogMetricDerivative H) x).le_opNorm r).trans
      (mul_le_mul_of_nonneg_right hdd hr)
  constructor
  · unfold chartHeatNormalizedAmplitudeLinearJet
    calc
      _ ≤ |fderiv ℝ A x r| * |(-1 + A x * (1 - v) * ‖r‖ ^ 2)| +
          |A x| * ‖chartHeatLogMetricDerivative H x‖ * ‖r‖ := by
        simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs] using norm_add_le
          ((fderiv ℝ A x r : ℂ) * ((-1 + A x * (1 - v) * ‖r‖ ^ 2 : ℝ) : ℂ))
          ((A x : ℂ) * chartHeatLogMetricDerivative H x * r)
      _ ≤ (M * ‖r‖) * (M * p ^ 2) + M * M * ‖r‖ := by gcongr
      _ ≤ (M * p) * (M * p ^ 2) + M * M * p ^ 3 := by
        gcongr
        exact hrp.trans hpp3
      _ = _ := by ring
  · unfold chartHeatNormalizedAmplitudeQuadraticJet
    calc
      _ ≤ (1 / 2 : ℝ) * |fderiv ℝ (fderiv ℝ A) x r r| *
            |(-1 + A x * (1 - v) * ‖r‖ ^ 2)| +
          |A x| * ‖fderiv ℝ (chartHeatLogMetricDerivative H) x r‖ * ‖r‖ := by
        simpa only [norm_mul, norm_div, norm_one, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_eq_abs] using norm_add_le
          ((1 / 2 : ℂ) * (fderiv ℝ (fderiv ℝ A) x r r : ℂ) *
            ((-1 + A x * (1 - v) * ‖r‖ ^ 2 : ℝ) : ℂ))
          ((A x : ℂ) * fderiv ℝ (chartHeatLogMetricDerivative H) x r * r)
      _ ≤ 1 * (M * ‖r‖ ^ 2) * (M * p ^ 2) + M * (M * ‖r‖) * ‖r‖ := by
        gcongr
        norm_num
      _ = M ^ 2 * (‖r‖ ^ 2 * p ^ 2) + M ^ 2 * ‖r‖ ^ 2 := by ring
      _ ≤ M ^ 2 * (p ^ 2 * p ^ 2) + M ^ 2 * p ^ 4 := by
        gcongr
        exact (pow_le_pow_left₀ hr hrp 2).trans hpp4
      _ = _ := by ring

end ArithCoh.Archimedean
