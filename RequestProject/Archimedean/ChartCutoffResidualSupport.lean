module

public import RequestProject.Archimedean.ChartCutoffFrozenResidual
public import Mathlib.Analysis.Calculus.FDeriv.Congr

/-! The literal weighted differential residual retains the target cutoff
support. This uses locality of the actual derivatives and does not assume
smoothness or positivity of a total metric outside its chart. -/

@[expose] public noncomputable section

open Filter TopologicalSpace
open scoped Topology ContDiff Distributions

namespace ArithCoh.Archimedean

theorem chartWeightedLaplacianCoefficient_eq_zero_of_eventuallyEq_zero
    (A H : ℂ → ℝ) {f : ℂ → ℂ} {x : ℂ} (hf : f =ᶠ[𝓝 x] 0) :
    chartWeightedLaplacianCoefficient A H f x = 0 := by
  have hdf : fderiv ℝ f =ᶠ[𝓝 x] fun _ => 0 := by
    simpa only [fderiv_zero, Pi.zero_apply] using hf.fderiv (𝕜 := ℝ)
  have hg : (fun z => (H z : ℂ) * localDbar f z) =ᶠ[𝓝 x] 0 := by
    filter_upwards [hdf] with z hz
    simp only [localDbar, hz, map_zero, mul_zero, Pi.zero_apply]
  have hdd : fderiv ℝ (fun z => (H z : ℂ) * localDbar f z) x = 0 := by
    simpa only [fderiv_zero, Pi.zero_apply] using hg.fderiv_eq (𝕜 := ℝ)
  simp only [chartWeightedLaplacianCoefficient, chartLocalDpartial, hdd,
    ContinuousLinearMap.zero_apply, mul_zero, sub_self, neg_zero]

theorem chartCutoffFrozenHeatResidual_target_zero (A H : ℂ → ℝ)
    (θ : ℂ → ℂ) (t : ℝ) {x : ℂ} (hx : x ∉ tsupport θ) (y : ℂ) :
    chartCutoffFrozenHeatResidual A H θ t x y = 0 := by
  have hθ : θ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
  have hθx : θ x = 0 := image_eq_zero_of_notMem_tsupport hx
  have hq : (fun z => chartCutoffFrozenHeatKernel A H θ t z y) =ᶠ[𝓝 x] 0 := by
    filter_upwards [hθ] with z hz
    change θ z = 0 at hz
    simp only [chartCutoffFrozenHeatKernel, hz, zero_mul, zero_div, Pi.zero_apply]
  have htime : (fun τ => chartCutoffFrozenHeatKernel A H θ τ x y) = fun _ => (0 : ℂ) := by
    funext τ
    simp only [chartCutoffFrozenHeatKernel, hθx, zero_mul, zero_div]
  unfold chartCutoffFrozenHeatResidual
  rw [htime, deriv_const, chartWeightedLaplacianCoefficient_eq_zero_of_eventuallyEq_zero A H hq]
  exact zero_add _

end ArithCoh.Archimedean
