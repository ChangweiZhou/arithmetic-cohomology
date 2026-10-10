module

public import RequestProject.Archimedean.ChartCutoffFrozenResidualExpansion

/-! Exact polynomial formulas for the true differential residual. The
source density A(y)H(y) is displayed explicitly, so subsequent Schur and
diagonal-product consumers use the same normalization. -/

@[expose] public noncomputable section

open TopologicalSpace
open scoped ContDiff Distributions

namespace ArithCoh.Archimedean

theorem chartCutoffFrozenHeatResidual_one_polynomial (A H : ℂ → ℝ) {t : ℝ}
    (ht : 0 < t) (x y : ℂ) (hAx : 0 < A x) (hHx : 0 < H x) (hAy : 0 < A y)
    (hH : ContDiffAt ℝ ∞ H x) :
    chartCutoffFrozenHeatResidual A H (fun _ => 1) t x y =
      (chartFrozenHeatGaussian (A y) t (x - y) : ℂ) /
        ((A y : ℂ) * (H y : ℂ) * (A x : ℂ)) *
      (((A x : ℂ) - (A y : ℂ)) *
          (-(t : ℂ)⁻¹ + (A y : ℂ) * (‖x - y‖ ^ 2 : ℝ) / (t : ℂ) ^ 2) +
        ((A y / t : ℝ) : ℂ) * chartHeatLogMetricDerivative H x * (x - y)) := by
  have hbar : chartPlaneDbar
      (fun w : ℂ => (chartFrozenHeatGaussian (A y) t (w - y) : ℂ)) x =
      -((A y / t : ℝ) : ℂ) * (x - y) * (chartFrozenHeatGaussian (A y) t (x - y) : ℂ) :=
    chartFrozenHeatGaussian_dbar (A y) t x y
  rw [chartCutoffFrozenHeatResidual_one_formula A H ht x y hAx hHx hAy hH,
    chartFrozenHeatGaussian_mixed, hbar]
  push_cast
  have hAn : (A x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hAx.ne'
  have hBn : (A y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hAy.ne'
  have htn : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  by_cases hHy : (H y : ℂ) = 0
  · simp [hHy]
  · field_simp [hAn, hBn, hHy, htn] <;> ring

theorem chartCutoffFrozenHeatResidual_one_density_polynomial (A H : ℂ → ℝ) {t : ℝ}
    (ht : 0 < t) (x y : ℂ) (hAx : 0 < A x) (hHx : 0 < H x)
    (hAy : 0 < A y) (hHy : 0 < H y) (hH : ContDiffAt ℝ ∞ H x) :
    ((A y * H y : ℝ) : ℂ) * chartCutoffFrozenHeatResidual A H (fun _ => 1) t x y =
      (chartFrozenHeatGaussian (A y) t (x - y) : ℂ) / (A x : ℂ) *
      (((A x : ℂ) - (A y : ℂ)) *
          (-(t : ℂ)⁻¹ + (A y : ℂ) * (‖x - y‖ ^ 2 : ℝ) / (t : ℂ) ^ 2) +
        ((A y / t : ℝ) : ℂ) * chartHeatLogMetricDerivative H x * (x - y)) := by
  rw [chartCutoffFrozenHeatResidual_one_polynomial A H ht x y hAx hHx hAy hH]
  push_cast
  have hAn : (A y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hAy.ne'
  have hHn : (H y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hHy.ne'
  field_simp [hAn, hHn] <;> ring

theorem chartCutoffFrozenHeatResidual_density_product (A H : ℂ → ℝ)
    {Ω : Opens ℂ} (θ : 𝓓(Ω, ℂ)) {t : ℝ} (ht : 0 < t) (x y : ℂ)
    (hAx : 0 < A x) (hHx : 0 < H x) (hAy : 0 < A y) (hHy : 0 < H y)
    (hH : ContDiffAt ℝ ∞ H x) :
    ((A y * H y : ℝ) : ℂ) * chartCutoffFrozenHeatResidual A H θ t x y =
      θ x * (((A y * H y : ℝ) : ℂ) *
          chartCutoffFrozenHeatResidual A H (fun _ => 1) t x y) +
        (chartFrozenHeatGaussian (A y) t (x - y) : ℂ) *
          chartWeightedLaplacianCoefficient A H θ x +
        (A x : ℂ)⁻¹ * ((A y / t : ℝ) : ℂ) *
          (chartFrozenHeatGaussian (A y) t (x - y) : ℂ) *
          (chartLocalDpartial θ x * (x - y) + star (x - y) * localDbar θ x) := by
  let G : ℂ → ℂ := fun z => (chartFrozenHeatGaussian (A y) t (z - y) : ℂ)
  let c : ℂ := ((A y * H y : ℝ) : ℂ)⁻¹
  have hG : DifferentiableAt ℝ G x :=
    (chartFrozenHeatGaussian_hasFDerivAt (A y) t x y).differentiableAt
  have hq : (fun z => chartCutoffFrozenHeatKernel A H (fun _ => 1) t z y) =
      (fun z => c * G z) := funext (fun z => chartCutoffFrozenHeatKernel_one A H t z y)
  have hdbar : localDbar (fun z => chartCutoffFrozenHeatKernel A H (fun _ => 1) t z y) x =
      c * (-((A y / t : ℝ) : ℂ) * (x - y) * G x) := by
    rw [hq, localDbar_const_mul hG c, localDbar_eq_chartPlaneDbar]
    exact congrArg (fun w : ℂ => c * w) (chartFrozenHeatGaussian_dbar (A y) t x y)
  have hdpartial : chartLocalDpartial
      (fun z => chartCutoffFrozenHeatKernel A H (fun _ => 1) t z y) x =
      c * (-((A y / t : ℝ) : ℂ) * star (x - y) * G x) := by
    rw [hq, chartLocalDpartial_const_mul hG c, chartLocalDpartial_eq_plane]
    exact congrArg (fun w : ℂ => c * w) (chartFrozenHeatGaussian_dpartial (A y) t x y)
  rw [chartCutoffFrozenHeatResidual_product_formula A H θ t x y hAx hHx hH,
    chartCutoffFrozenHeatKernel_one, hdbar, hdpartial]
  dsimp [c, G]
  have hn : ((A y * H y : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_pos hAy hHy).ne'
  field_simp [hn] <;> ring

end ArithCoh.Archimedean
