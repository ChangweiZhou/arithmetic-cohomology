module

public import RequestProject.Archimedean.ChartSourceFrozenHeatKernel
public import RequestProject.Archimedean.ChartWeightedDbarAdjointTest

/-! Literal weighted frozen heat kernel and its actual differential residual.
The expanded Gaussian formula is a separate theorem to be proved from these
definitions; the residual is not introduced through a supplied estimate. -/

@[expose] public noncomputable section

open TopologicalSpace
open scoped ContDiff Distributions

namespace ArithCoh.Archimedean

def chartLocalDpartial (f : ℂ → ℂ) (x : ℂ) : ℂ :=
  (2 : ℂ)⁻¹ * (fderiv ℝ f x 1 - Complex.I * fderiv ℝ f x Complex.I)

def chartWeightedLaplacianCoefficient (A H : ℂ → ℝ) (f : ℂ → ℂ) (x : ℂ) : ℂ :=
  -(((A x * H x : ℝ) : ℂ)⁻¹ *
    chartLocalDpartial (fun z => (H z : ℂ) * localDbar f z) x)

theorem chartWeightedLaplacianCoefficient_test {Ω : Opens ℂ}
    (A H : ℂ → ℝ) (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
    (hApos : ∀ z ∈ Ω, 0 < A z) (hHpos : ∀ z ∈ Ω, 0 < H z)
    (f : 𝓓(Ω, ℂ)) (x : ℂ) :
    chartWeightedDbarAdjointTest A H hA hH hApos hHpos (chartDbar Ω f) x =
      chartWeightedLaplacianCoefficient A H f x := rfl

def chartCutoffFrozenHeatKernel (A H : ℂ → ℝ) (θ : ℂ → ℂ)
    (t : ℝ) (x y : ℂ) : ℂ :=
  θ x * (chartFrozenHeatGaussian (A y) t (x - y) : ℂ) /
    ((A y * H y : ℝ) : ℂ)

def chartCutoffFrozenHeatResidual (A H : ℂ → ℝ) (θ : ℂ → ℂ)
    (t : ℝ) (x y : ℂ) : ℂ :=
  deriv (fun τ : ℝ => chartCutoffFrozenHeatKernel A H θ τ x y) t +
    chartWeightedLaplacianCoefficient A H (fun z => chartCutoffFrozenHeatKernel A H θ t z y) x

theorem chartCutoffFrozenHeatResidual_eq_differential (A H : ℂ → ℝ) (θ : ℂ → ℂ)
    (t : ℝ) (x y : ℂ) :
    chartCutoffFrozenHeatResidual A H θ t x y =
      deriv (fun τ : ℝ => chartCutoffFrozenHeatKernel A H θ τ x y) t +
        chartWeightedLaplacianCoefficient A H
          (fun z => chartCutoffFrozenHeatKernel A H θ t z y) x := rfl

end ArithCoh.Archimedean
