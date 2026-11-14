module
public import RequestProject.Jorgenson.Degeneration.SpinRadialUniformHeatEnergy

/-! Actual radial differentiation of the SAME original spin heat, defined
through the proved closed free derivative domain with uniform norm control. -/
@[expose] public noncomputable section
open MeasureTheory
namespace ArithCoh.Jorgenson.Degeneration.Spin

variable (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℤ) {t : ℝ} (ht : 0 < t)

def radialModeHeatFreeDomainLinear : RadialL2 →ₗ[ℂ] (closedFactor ℓ 0 hℓ).domain :=
  (radialModeHeat ℓ hℓ n t).toLinearMap.codRestrict _
    (fun u => (radialModeHeat_free_derivative_energy ℓ hℓ n ht u).choose)

def radialModeHeatFreeDerivativeLinear : RadialL2 →ₗ[ℂ] RadialL2 :=
  (closedFactor ℓ 0 hℓ).toFun.comp (radialModeHeatFreeDomainLinear ℓ hℓ n ht)

theorem radialModeHeatFreeDerivative_energy (u : RadialL2) :
    ‖radialModeHeatFreeDerivativeLinear ℓ hℓ n ht u‖ ^ 2 ≤
      (Real.exp (-1) / t + 1 / 2) * ‖u‖ ^ 2 :=
  (radialModeHeat_free_derivative_energy ℓ hℓ n ht u).choose_spec

theorem radialModeHeatFreeDerivative_norm (u : RadialL2) :
    ‖radialModeHeatFreeDerivativeLinear ℓ hℓ n ht u‖ ≤ Real.sqrt (Real.exp (-1) / t + 1 / 2) * ‖u‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow,Real.sq_sqrt (by positivity : 0 ≤ Real.exp (-1) / t + 1 / 2)]
  exact radialModeHeatFreeDerivative_energy ℓ hℓ n ht u

def radialModeHeatFreeDerivative : RadialL2 →L[ℂ] RadialL2 :=
  (radialModeHeatFreeDerivativeLinear ℓ hℓ n ht).mkContinuous (Real.sqrt (Real.exp (-1) / t + 1 / 2))
    (radialModeHeatFreeDerivative_norm ℓ hℓ n ht)

theorem radialModeHeatFreeDerivative_graph (u : RadialL2) :
    (radialModeHeat ℓ hℓ n t u,radialModeHeatFreeDerivative ℓ hℓ n ht u) ∈ (closedFactor ℓ 0 hℓ).graph :=
  (closedFactor ℓ 0 hℓ).mem_graph (radialModeHeatFreeDomainLinear ℓ hℓ n ht u)

theorem radialModeHeatFreeDerivative_opNorm :
    ‖radialModeHeatFreeDerivative ℓ hℓ n ht‖ ≤ Real.sqrt (Real.exp (-1) / t + 1 / 2) :=
  (radialModeHeatFreeDerivative ℓ hℓ n ht).opNorm_le_bound (Real.sqrt_nonneg _)
    (radialModeHeatFreeDerivative_norm ℓ hℓ n ht)

end ArithCoh.Jorgenson.Degeneration.Spin
