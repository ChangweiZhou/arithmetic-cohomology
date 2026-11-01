module

public import RequestProject.Jorgenson.Degeneration.FayAngularSeries
public import RequestProject.Jorgenson.Degeneration.FayExteriorCorrection

/-! # Contour corrections and the actual Cauchy coefficients

This identifies integration of a reflected analytic tail with the convergent
series of fixed-kernel Cauchy coefficients used by the sewing operator.
-/

@[expose] public noncomputable section

namespace ArithCoh.Jorgenson.Degeneration.Fay

open Complex

theorem circleCoefficient_angular (f : ℂ → ℂ) (m : AngularFunctions) (ρ : ℝ)
    (hρ : 0 < ρ) (hm : ∀ t, f (circleMap 0 ρ t) = m t) (n : ℕ) :
    circleCoefficient f ρ (n + 1) =
      (2 * Real.pi : ℂ)⁻¹ * weightedIntegralCLM m ((circleInverse ρ hρ) ^ (n + 1)) := by
  unfold circleCoefficient circleIntegral
  rw [smul_eq_mul, weightedIntegralCLM_apply, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  dsimp only
  rw [(hasDerivAt_circleMap 0 ρ t).deriv, hm t]
  change (2 * (Real.pi : ℂ) * I)⁻¹ *
    ((circleMap 0 ρ t * I) * (m t / circleMap 0 ρ t ^ (n + 1 + 1))) =
      (2 * (Real.pi : ℂ))⁻¹ * (m t * ((circleMap 0 ρ t)⁻¹) ^ (n + 1))
  have hz : circleMap 0 ρ t ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [norm_circleMap_zero, abs_of_pos hρ]
    exact hρ.ne'
  simp only [inv_pow]
  field_simp [hz]
  ring

/-- Exact infinite-series formula for an actual contour correction. -/
theorem weightedIntegral_angularWeight (f : ℂ → ℂ) (m : AngularFunctions)
    (a : CoeffSpace) (j : Fin 2) (τ : ℂ) (ρ : ℝ) (hρ : 0 < ρ) (hτ : ‖τ‖ < ρ)
    (hm : ∀ t, f (circleMap 0 ρ t) = m t) :
    weightedIntegralCLM m (angularWeight a j τ hρ hτ) =
      ∑' n, τ ^ (n + 1) * a (j, n) * circleCoefficient f ρ (n + 1) := by
  rw [angularWeight_eq_series, map_smul]
  have hs := angularTerm_integral_hasSum a j τ ρ hρ hτ m
  rw [← hs.tsum_eq, smul_eq_mul, ← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [angularTerm, map_smul, circleCoefficient_angular f m ρ hρ hm]
  simp only [smul_eq_mul]
  ring

/-- The actual exterior differential has precisely the Cauchy expansion
of the fixed kernel at every exterior point. -/
theorem exteriorCorrection_series {M : Type*} [TopologicalSpace M]
    {S : ArithCoh.Jorgenson.Surface.FiniteHolAtlas M}
    (κ : Differentials.Differential S AngularFunctions)
    (a : CoeffSpace) (j : Fin 2) (τ : ℂ) (ρ : ℝ) (hρ : 0 < ρ) (hτ : ‖τ‖ < ρ)
    (i : S.ι) (z : ℂ) (f : ℂ → ℂ)
    (hf : ∀ t, f (circleMap 0 ρ t) = Differentials.coefficient κ i z t) :
    Differentials.coefficient (exteriorCorrection κ (angularWeight a j τ hρ hτ)) i z =
      ∑' n, τ ^ (n + 1) * a (j, n) * circleCoefficient f ρ (n + 1) := by
  rw [← weightedIntegral_angularWeight f (Differentials.coefficient κ i z)
    a j τ ρ hρ hτ hf]
  apply intervalIntegral.integral_congr
  intro t ht
  exact mul_comm _ _

end ArithCoh.Jorgenson.Degeneration.Fay
