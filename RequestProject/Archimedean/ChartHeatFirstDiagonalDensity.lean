module

public import RequestProject.Archimedean.ChartFrozenResidualExpansion

/-! The literal first diagonal correction density uses the original weighted
frozen kernel, its differential residual, and the exact A(z) H(z) measure. -/

@[expose] public noncomputable section

open scoped ContDiff

namespace ArithCoh.Archimedean

def chartHeatFirstDiagonalDensity (A H : ℂ → ℝ)
    (u v : ℝ) (x z : ℂ) : ℂ :=
  ((A z * H z : ℝ) : ℂ) *
    chartCutoffFrozenHeatKernel A H (fun _ => 1) u x z *
    chartCutoffFrozenHeatResidual A H (fun _ => 1) v z x

def chartHeatFirstDiagonalAmplitude (A H : ℂ → ℝ)
    (v : ℝ) (x z : ℂ) : ℂ :=
  ((A z - A x : ℝ) : ℂ) *
      ((-1 / v + A x * ‖z - x‖ ^ 2 / v ^ 2 : ℝ) : ℂ) +
    ((A x / v : ℝ) : ℂ) * chartHeatLogMetricDerivative H z * (z - x)

theorem chartHeatFirstDiagonalDensity_formula {A H : ℂ → ℝ} {u v : ℝ}
    (hu : 0 < u) (hv : 0 < v) (x z : ℂ)
    (hAx : 0 < A x) (hHx : 0 < H x) (hAz : 0 < A z) (hHz : 0 < H z)
    (hH : ContDiffAt ℝ ∞ H z) :
    chartHeatFirstDiagonalDensity A H u v x z =
      (((Real.pi ^ 2 * u * v * H x : ℝ) : ℂ)⁻¹) *
        chartHeatFirstDiagonalAmplitude A H v x z *
        (Real.exp (-(A z / u) * ‖z - x‖ ^ 2) : ℂ) *
        (Real.exp (-(A x / v) * ‖z - x‖ ^ 2) : ℂ) := by
  have hdb : chartPlaneDbar
      (fun w : ℂ => (chartFrozenHeatGaussian (A x) v (w - x) : ℂ)) z =
      -((A x / v : ℝ) : ℂ) * (z - x) *
        (chartFrozenHeatGaussian (A x) v (z - x) : ℂ) :=
    chartFrozenHeatGaussian_dbar (A x) v z x
  unfold chartHeatFirstDiagonalDensity
  rw [chartCutoffFrozenHeatKernel_one,
    chartCutoffFrozenHeatResidual_one_formula A H hv z x hAz hHz hAx hH,
    chartFrozenHeatGaussian_mixed, hdb]
  unfold chartFrozenHeatGaussian chartHeatFirstDiagonalAmplitude
  rw [norm_sub_rev x z]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero,
    Complex.ofReal_ne_zero.mpr hu.ne', Complex.ofReal_ne_zero.mpr hv.ne',
    Complex.ofReal_ne_zero.mpr hAx.ne', Complex.ofReal_ne_zero.mpr hHx.ne',
    Complex.ofReal_ne_zero.mpr hAz.ne', Complex.ofReal_ne_zero.mpr hHz.ne']
  <;> ring

end ArithCoh.Archimedean
