module

public import RequestProject.Archimedean.ChartCutoffFrozenResidualExpansion
public import Mathlib.Analysis.Calculus.FDeriv.Congr

/-! The literal differential-cutoff commutator and its actual support away
from a region where the cutoff equals one. The product formula is reused;
no off-diagonal decay or derivative-support estimate is assumed. -/

@[expose] public noncomputable section

open Filter TopologicalSpace Set Metric
open scoped Topology ContDiff Distributions

namespace ArithCoh.Archimedean

def chartHeatCutoffCommutatorDensity (A H : ℂ → ℝ) (θ : ℂ → ℂ)
    (t : ℝ) (x y : ℂ) : ℂ :=
  ((A y*H y : ℝ) : ℂ) *
    (chartCutoffFrozenHeatResidual A H θ t x y -
      θ x * chartCutoffFrozenHeatResidual A H (fun _ => 1) t x y)

theorem chartHeatCutoffCommutatorDensity_formula {Ω : Opens ℂ}
    (A H : ℂ → ℝ) (θ : 𝓓(Ω, ℂ)) (t : ℝ) (x y : ℂ)
    (hAx : 0 < A x) (hHx : 0 < H x) (hH : ContDiffAt ℝ ∞ H x) :
    chartHeatCutoffCommutatorDensity A H θ t x y =
      ((A y*H y : ℝ) : ℂ) *
        (chartCutoffFrozenHeatKernel A H (fun _ => 1) t x y *
            chartWeightedLaplacianCoefficient A H θ x -
          (A x : ℂ)⁻¹ *
            (chartLocalDpartial θ x *
                localDbar (fun z => chartCutoffFrozenHeatKernel A H (fun _ => 1) t z y) x +
              chartLocalDpartial (fun z => chartCutoffFrozenHeatKernel A H (fun _ => 1) t z y) x *
                localDbar θ x)) := by
  unfold chartHeatCutoffCommutatorDensity
  rw [chartCutoffFrozenHeatResidual_product_formula A H θ t x y hAx hHx hH]
  ring

theorem chartHeatCutoffCommutatorDensity_eq_zero_of_eventuallyEq_one {Ω : Opens ℂ}
    (A H : ℂ → ℝ) (θ : 𝓓(Ω, ℂ)) (t : ℝ) (x y : ℂ)
    (hAx : 0 < A x) (hHx : 0 < H x) (hH : ContDiffAt ℝ ∞ H x)
    (hθ : (θ : ℂ → ℂ) =ᶠ[𝓝 x] 1) :
    chartHeatCutoffCommutatorDensity A H θ t x y = 0 := by
  have hdθ : fderiv ℝ (θ : ℂ → ℂ) =ᶠ[𝓝 x] fun _ => 0 := by
    simpa only [fderiv_one, Pi.zero_apply] using hθ.fderiv (𝕜 := ℝ)
  have hdθx : fderiv ℝ (θ : ℂ → ℂ) x = 0 := hdθ.self_of_nhds
  have hdbar : localDbar θ x = 0 := by
    simp only [localDbar, hdθx, map_zero]
  have hpartial : chartLocalDpartial θ x = 0 := by
    simp only [chartLocalDpartial, hdθx, ContinuousLinearMap.zero_apply,
      mul_zero, sub_self]
  have hg : (fun z => (H z : ℂ) * localDbar θ z) =ᶠ[𝓝 x] 0 := by
    filter_upwards [hdθ] with z hz
    simp only [localDbar, hz, map_zero, mul_zero, Pi.zero_apply]
  have hdd : fderiv ℝ (fun z => (H z : ℂ) * localDbar θ z) x = 0 := by
    simpa only [fderiv_zero, Pi.zero_apply] using hg.fderiv_eq (𝕜 := ℝ)
  have hlap : chartWeightedLaplacianCoefficient A H θ x = 0 := by
    simp only [chartWeightedLaplacianCoefficient, chartLocalDpartial, hdd,
      ContinuousLinearMap.zero_apply, mul_zero, sub_self, neg_zero]
  rw [chartHeatCutoffCommutatorDensity_formula A H θ t x y hAx hHx hH]
  simp only [hlap, hpartial, hdbar, zero_mul, mul_zero, add_zero, sub_self]

theorem chartHeatCutoffCommutatorDensity_nonzero_distance {Ω : Opens ℂ}
    (A H : ℂ → ℝ) (hH : ContDiffOn ℝ ∞ H Ω)
    (hApos : ∀ z ∈ Ω, 0 < A z) (hHpos : ∀ z ∈ Ω, 0 < H z)
    (θ : 𝓓(Ω, ℂ)) {x₀ : ℂ} {d : ℝ}
    (hflat : ∀ z ∈ ball x₀ d, θ z = 1) (t : ℝ) (x y : ℂ)
    (hne : chartHeatCutoffCommutatorDensity A H θ t x y ≠ 0) :
    d ≤ ‖x-x₀‖ := by
  by_contra hfar
  have hxball : x ∈ ball x₀ d := by
    simpa only [mem_ball, dist_eq_norm] using lt_of_not_ge hfar
  have hθx : θ x = 1 := hflat x hxball
  have hxS : x ∈ tsupport θ := subset_closure (by
    change θ x ≠ 0
    rw [hθx]
    exact one_ne_zero)
  have hxΩ : x ∈ Ω := θ.tsupport_subset hxS
  have hnear : (θ : ℂ → ℂ) =ᶠ[𝓝 x] 1 := by
    filter_upwards [isOpen_ball.mem_nhds hxball] with z hz
    exact hflat z hz
  exact hne (chartHeatCutoffCommutatorDensity_eq_zero_of_eventuallyEq_one A H θ t x y
    (hApos x hxΩ) (hHpos x hxΩ) (hH.contDiffAt (Ω.isOpen.mem_nhds hxΩ)) hnear)

end ArithCoh.Archimedean
