module

public import RequestProject.Archimedean.ChartHeatFirstDiagonalDensity
public import RequestProject.Archimedean.ChartFrozenResidualPolynomial

/-! The literal right-associated two-residual density and its exact source
measure cancellation. Every residual is the original differential residual. -/

@[expose] public noncomputable section

open scoped ContDiff

namespace ArithCoh.Archimedean

def chartHeatSecondDiagonalDensity (A H : ℂ → ℝ)
    (u v w : ℝ) (x z y : ℂ) : ℂ :=
  ((A z * H z : ℝ) : ℂ) * ((A y * H y : ℝ) : ℂ) *
    (chartCutoffFrozenHeatKernel A H (fun _ => 1) u x z *
      (chartCutoffFrozenHeatResidual A H (fun _ => 1) v z y *
        chartCutoffFrozenHeatResidual A H (fun _ => 1) w y x))

theorem chartHeatSecondDiagonalDensity_formula {A H : ℂ → ℝ} {u v w : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (x z y : ℂ)
    (hAx : 0 < A x) (hHx : 0 < H x) (hAz : 0 < A z) (hHz : 0 < H z)
    (hAy : 0 < A y) (hHy : 0 < H y)
    (hHzd : ContDiffAt ℝ ∞ H z) (hHyd : ContDiffAt ℝ ∞ H y) :
    chartHeatSecondDiagonalDensity A H u v w x z y =
      (((Real.pi ^ 3 * H x * u * v * w : ℝ) : ℂ)⁻¹) *
        (chartHeatFirstDiagonalAmplitude A H v y z * chartHeatFirstDiagonalAmplitude A H w x y) *
        ((Real.exp (-(A z / u) * ‖z-x‖ ^ 2) : ℂ) *
          (Real.exp (-(A y / v) * ‖z-y‖ ^ 2) : ℂ) *
          (Real.exp (-(A x / w) * ‖y-x‖ ^ 2) : ℂ)) := by
  unfold chartHeatSecondDiagonalDensity
  rw [chartCutoffFrozenHeatKernel_one,
    chartCutoffFrozenHeatResidual_one_polynomial A H hv z y hAz hHz hAy hHzd,
    chartCutoffFrozenHeatResidual_one_polynomial A H hw y x hAy hHy hAx hHyd]
  unfold chartFrozenHeatGaussian chartHeatFirstDiagonalAmplitude
  rw [norm_sub_rev x z]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero,
    Complex.ofReal_ne_zero.mpr hu.ne', Complex.ofReal_ne_zero.mpr hv.ne',
    Complex.ofReal_ne_zero.mpr hw.ne', Complex.ofReal_ne_zero.mpr hAx.ne',
    Complex.ofReal_ne_zero.mpr hHx.ne', Complex.ofReal_ne_zero.mpr hAz.ne',
    Complex.ofReal_ne_zero.mpr hHz.ne', Complex.ofReal_ne_zero.mpr hAy.ne',
    Complex.ofReal_ne_zero.mpr hHy.ne']
  <;> ring

end ArithCoh.Archimedean
