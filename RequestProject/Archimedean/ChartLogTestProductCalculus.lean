module

public import RequestProject.Archimedean.ChartCutoffEnergy
public import RequestProject.Archimedean.ChartDbarAdjoint
public import Mathlib.Tactic.Abel

/-! Actual smooth test-product differentiation for the logarithmic parametrix. -/

@[expose] public noncomputable section

open Complex TopologicalSpace
open scoped ContDiff Distributions

namespace ArithCoh.Archimedean

/-- Multiplication of two genuine smooth tests, retaining the second test's open carrier. -/
def chartLogTestProduct {Ω Υ : Opens ℂ} (χ : 𝓓(Ω, ℂ)) (φ : 𝓓(Υ, ℂ)) : 𝓓(Υ, ℂ) :=
  chartTestMul χ χ.contDiff φ

@[simp] theorem chartLogTestProduct_apply {Ω Υ : Opens ℂ}
    (χ : 𝓓(Ω, ℂ)) (φ : 𝓓(Υ, ℂ)) (z : ℂ) :
    chartLogTestProduct χ φ z = χ z * φ z := rfl

theorem chartLogTestProduct_add_left {Ω Υ : Opens ℂ}
    (χ η : 𝓓(Ω, ℂ)) (φ : 𝓓(Υ, ℂ)) :
    chartLogTestProduct (χ + η) φ = chartLogTestProduct χ φ + chartLogTestProduct η φ := by
  ext z
  change (χ z + η z) * φ z = χ z * φ z + η z * φ z
  ring

theorem chartLogTestProduct_add_right {Ω Υ : Opens ℂ}
    (χ : 𝓓(Ω, ℂ)) (φ ψ : 𝓓(Υ, ℂ)) :
    chartLogTestProduct χ (φ + ψ) = chartLogTestProduct χ φ + chartLogTestProduct χ ψ := by
  ext z
  change χ z * (φ z + ψ z) = χ z * φ z + χ z * ψ z
  ring

/-- The real derivative product rule is proved on the actual test coefficients. -/
theorem chartLogTestProduct_directional {Ω Υ : Opens ℂ}
    (χ : 𝓓(Ω, ℂ)) (φ : 𝓓(Υ, ℂ)) (v : ℂ) :
    chartDirectional Υ v (chartLogTestProduct χ φ) =
      chartLogTestProduct (chartDirectional Ω v χ) φ +
        chartLogTestProduct χ (chartDirectional Υ v φ) := by
  ext z
  change fderiv ℝ (fun w => χ w * φ w) z v =
    fderiv ℝ χ z v * φ z + χ z * fderiv ℝ φ z v
  rw [fderiv_fun_mul (χ.contDiff.differentiable (by simp) z)
    (φ.contDiff.differentiable (by simp) z)]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

/-- A second directional differentiation has the two actual cross terms. -/
theorem chartLogTestProduct_directional_squared {Ω Υ : Opens ℂ}
    (χ : 𝓓(Ω, ℂ)) (φ : 𝓓(Υ, ℂ)) (v : ℂ) :
    chartDirectional Υ v (chartDirectional Υ v (chartLogTestProduct χ φ)) =
      chartLogTestProduct (chartDirectional Ω v (chartDirectional Ω v χ)) φ +
        chartLogTestProduct (chartDirectional Ω v χ) (chartDirectional Υ v φ) +
        chartLogTestProduct (chartDirectional Ω v χ) (chartDirectional Υ v φ) +
        chartLogTestProduct χ (chartDirectional Υ v (chartDirectional Υ v φ)) := by
  rw [chartLogTestProduct_directional, map_add,
    chartLogTestProduct_directional, chartLogTestProduct_directional]
  abel

/-- The literal test Laplacian product formula, proved entirely on smooth factors. -/
theorem chartLogTestProduct_laplacian {Ω Υ : Opens ℂ}
    (χ : 𝓓(Ω, ℂ)) (φ : 𝓓(Υ, ℂ)) :
    chartLaplacian Υ (chartLogTestProduct χ φ) =
      chartLogTestProduct (chartLaplacian Ω χ) φ +
        chartLogTestProduct χ (chartLaplacian Υ φ) +
        (2 : ℂ) • (chartLogTestProduct (chartDirectional Ω 1 χ) (chartDirectional Υ 1 φ) +
          chartLogTestProduct (chartDirectional Ω I χ) (chartDirectional Υ I φ)) := by
  change chartDirectional Υ 1 (chartDirectional Υ 1 (chartLogTestProduct χ φ)) +
      chartDirectional Υ I (chartDirectional Υ I (chartLogTestProduct χ φ)) =
    chartLogTestProduct (chartDirectional Ω 1 (chartDirectional Ω 1 χ) +
      chartDirectional Ω I (chartDirectional Ω I χ)) φ +
    chartLogTestProduct χ (chartDirectional Υ 1 (chartDirectional Υ 1 φ) +
      chartDirectional Υ I (chartDirectional Υ I φ)) +
    (2 : ℂ) • (chartLogTestProduct (chartDirectional Ω 1 χ) (chartDirectional Υ 1 φ) +
      chartLogTestProduct (chartDirectional Ω I χ) (chartDirectional Υ I φ))
  rw [chartLogTestProduct_directional_squared, chartLogTestProduct_directional_squared,
    chartLogTestProduct_add_left, chartLogTestProduct_add_right, two_smul]
  abel

end ArithCoh.Archimedean
