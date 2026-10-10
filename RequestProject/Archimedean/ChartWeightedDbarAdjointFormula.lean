module

public import RequestProject.Archimedean.ChartCutoffFrozenResidual
public import RequestProject.Archimedean.ChartHeatLogMetricDerivative
public import RequestProject.Archimedean.ChartFrozenHeatGaussianEquation
public import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! Actual local product rules and the logarithmic-metric expression for
the already defined weighted differential operator. -/

@[expose] public noncomputable section

open scoped ContDiff

namespace ArithCoh.Archimedean

theorem chartLocalDpartial_eq_plane (f : ℂ → ℂ) (x : ℂ) :
    chartLocalDpartial f x = chartPlaneDpartial f x := by
  unfold chartLocalDpartial chartPlaneDpartial
  ring

theorem localDbar_eq_chartPlaneDbar (f : ℂ → ℂ) (x : ℂ) :
    localDbar f x = chartPlaneDbar f x := by
  unfold localDbar chartPlaneDbar
  rw [dbarCoefficient_apply]
  ring

theorem chartLocalDpartial_mul {f g : ℂ → ℂ} {x : ℂ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    chartLocalDpartial (fun z => f z * g z) x =
      f x * chartLocalDpartial g x + g x * chartLocalDpartial f x := by
  simpa only [chartLocalDpartial_eq_plane] using chartPlaneDpartial_mul hf hg

theorem chartLocalDbar_mul {f g : ℂ → ℂ} {x : ℂ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    localDbar (fun z => f z * g z) x =
      f x * localDbar g x + g x * localDbar f x := by
  unfold localDbar
  rw [fderiv_fun_mul hf hg]
  simp only [dbarCoefficient_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

theorem chartWeightedLaplacianCoefficient_logMetric {A H : ℂ → ℝ} {f : ℂ → ℂ} {x : ℂ}
    (hH : ContDiffAt ℝ ∞ H x) (hAx : 0 < A x) (hHx : 0 < H x)
    (hdf : DifferentiableAt ℝ (localDbar f) x) :
    chartWeightedLaplacianCoefficient A H f x =
      -(A x : ℂ)⁻¹ * (chartLocalDpartial (localDbar f) x +
        chartHeatLogMetricDerivative H x * localDbar f x) := by
  have hHc : DifferentiableAt ℝ (fun z => (H z : ℂ)) x :=
    (Complex.ofRealCLM.contDiff.contDiffAt.comp x hH).differentiableAt (by simp)
  have hAn : (A x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hAx.ne'
  have hHn : (H x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hHx.ne'
  unfold chartWeightedLaplacianCoefficient
  rw [chartLocalDpartial_mul hHc hdf, Complex.ofReal_mul]
  change -(((A x : ℂ) * (H x : ℂ))⁻¹ *
      ((H x : ℂ) * chartLocalDpartial (localDbar f) x +
        localDbar f x * chartLocalDpartial (fun z => (H z : ℂ)) x)) =
    -(A x : ℂ)⁻¹ * (chartLocalDpartial (localDbar f) x +
      ((H x : ℂ)⁻¹ * chartLocalDpartial (fun z => (H z : ℂ)) x) * localDbar f x)
  field_simp [hAn, hHn] <;> ring

end ArithCoh.Archimedean
