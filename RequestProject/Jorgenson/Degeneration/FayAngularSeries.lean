module

public import RequestProject.Jorgenson.Degeneration.FayAngularWeights

/-! # Uniformly convergent angular sewing series

The reflected disk series converges in the norm of bounded continuous angular
functions. A fixed contour functional can therefore be applied term by term.
-/

@[expose] public noncomputable section

open scoped BoundedContinuousFunction

namespace ArithCoh.Jorgenson.Degeneration.Fay

def circleInverse (ρ : ℝ) (hρ : 0 < ρ) : AngularFunctions :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun t => (circleMap 0 ρ t)⁻¹)
    ((continuous_circleMap 0 ρ).inv₀ (fun t => by
      apply norm_ne_zero_iff.mp
      rw [norm_circleMap_zero, abs_of_pos hρ]
      exact hρ.ne')) ρ⁻¹
    (fun t => by rw [norm_inv, norm_circleMap_zero, abs_of_pos hρ])

@[simp] theorem circleInverse_apply (ρ : ℝ) (hρ : 0 < ρ) (t : ℝ) :
    circleInverse ρ hρ t = (circleMap 0 ρ t)⁻¹ := rfl

theorem circleInverse_norm (ρ : ℝ) (hρ : 0 < ρ) : ‖circleInverse ρ hρ‖ ≤ ρ⁻¹ := by
  apply BoundedContinuousFunction.norm_ofNormedAddCommGroup_le
  positivity

def angularTerm (a : CoeffSpace) (j : Fin 2) (τ : ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (n : ℕ) : AngularFunctions :=
  (τ ^ (n + 1) * a (j, n)) • (circleInverse ρ hρ) ^ (n + 1)

theorem angularTerm_bound (a : CoeffSpace) (j : Fin 2) (τ : ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (n : ℕ) : ‖angularTerm a j τ ρ hρ n‖ ≤ ‖a‖ * (‖τ‖ / ρ) ^ (n + 1) := by
  rw [angularTerm, norm_smul, norm_mul, norm_pow]
  calc
    _ ≤ (‖τ‖ ^ (n + 1) * ‖a‖) * (ρ⁻¹) ^ (n + 1) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (a.norm_coe_le_norm (j, n)) (by positivity))
        ((norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) (circleInverse_norm ρ hρ) _))
        (norm_nonneg _) (by positivity)
    _ = _ := by rw [div_eq_mul_inv, mul_pow]; ring

theorem angularTerm_summable (a : CoeffSpace) (j : Fin 2) (τ : ℂ) (ρ : ℝ)
    (hρ : 0 < ρ) (hτ : ‖τ‖ < ρ) : Summable (angularTerm a j τ ρ hρ) := by
  have hq : ‖τ‖ / ρ < 1 := (div_lt_one hρ).mpr hτ
  have hs : Summable (fun n : ℕ => (‖a‖ * (‖τ‖ / ρ)) * (‖τ‖ / ρ) ^ n) :=
    (summable_geometric_of_lt_one (by positivity) hq).mul_left _
  apply hs.of_norm_bounded
  intro n
  convert angularTerm_bound a j τ ρ hρ n using 1; ring

theorem angularSeries_apply (a : CoeffSpace) (j : Fin 2) (τ : ℂ) (ρ : ℝ)
    (hρ : 0 < ρ) (hτ : ‖τ‖ < ρ) (t : ℝ) :
    (∑' n, angularTerm a j τ ρ hρ n) t =
      (τ / circleMap 0 ρ t) * coefficientFunction a j (τ / circleMap 0 ρ t) := by
  have hs := (BoundedContinuousFunction.evalCLM ℂ t).hasSum
    (angularTerm_summable a j τ ρ hρ hτ).hasSum
  calc
    _ = ∑' n, angularTerm a j τ ρ hρ n t := hs.tsum_eq.symm
    _ = ∑' n, (τ / circleMap 0 ρ t) *
        (a (j, n) * (τ / circleMap 0 ρ t) ^ n) := by
      apply tsum_congr
      intro n
      change (τ ^ (n + 1) * a (j, n)) * ((circleMap 0 ρ t)⁻¹) ^ (n + 1) = _
      simp only [div_eq_mul_inv, mul_pow, pow_succ]
      ring
    _ = _ := by rw [tsum_mul_left, coefficientFunction_eq_tsum]

/-- The bounded angular function is exactly the normalized uniformly
convergent series, not just a pointwise formal expansion. -/
theorem angularWeight_eq_series (a : CoeffSpace) (j : Fin 2) (τ : ℂ) (ρ : ℝ)
    (hρ : 0 < ρ) (hτ : ‖τ‖ < ρ) :
    angularWeight a j τ hρ hτ =
      (2 * Real.pi : ℂ)⁻¹ • ∑' n, angularTerm a j τ ρ hρ n := by
  apply BoundedContinuousFunction.ext
  intro t
  change angularWeightValue a j τ ρ t =
    (2 * Real.pi : ℂ)⁻¹ * (∑' n, angularTerm a j τ ρ hρ n) t
  rw [angularSeries_apply a j τ ρ hρ hτ t]
  exact mul_assoc _ _ _

/-- Termwise contour integration is justified in the Banach norm. -/
theorem angularTerm_integral_hasSum (a : CoeffSpace) (j : Fin 2) (τ : ℂ) (ρ : ℝ)
    (hρ : 0 < ρ) (hτ : ‖τ‖ < ρ) (m : AngularFunctions) :
    HasSum (fun n => weightedIntegralCLM m (angularTerm a j τ ρ hρ n))
      (weightedIntegralCLM m (∑' n, angularTerm a j τ ρ hρ n)) :=
  (weightedIntegralCLM m).hasSum (angularTerm_summable a j τ ρ hρ hτ).hasSum

end ArithCoh.Jorgenson.Degeneration.Fay
