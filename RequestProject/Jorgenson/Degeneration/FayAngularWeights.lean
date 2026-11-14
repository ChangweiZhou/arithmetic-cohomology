module

public import RequestProject.Jorgenson.Degeneration.FayContourFunctional
public import RequestProject.Jorgenson.Degeneration.FayCoefficientFunctions
public import Mathlib.MeasureTheory.Integral.CircleIntegral

/-! # The actual sewing weights on a fixed pole circle

The weight is the reflected holomorphic tail multiplied by τ/w and by 1/(2π).
This includes the derivative iw of the pole circle and the Cauchy normalization.
-/

@[expose] public noncomputable section

open Set
open scoped BoundedContinuousFunction

namespace ArithCoh.Jorgenson.Degeneration.Fay

variable (a : CoeffSpace) (j : Fin 2) (τ : ℂ) {ρ : ℝ} (hρ : 0 < ρ) (hτ : ‖τ‖ < ρ)

def angularWeightValue (ρ : ℝ) (t : ℝ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ * (τ / circleMap 0 ρ t) *
    coefficientFunction a j (τ / circleMap 0 ρ t)

include hρ in
theorem reflectedCircle_norm (t : ℝ) : ‖τ / circleMap 0 ρ t‖ = ‖τ‖ / ρ := by
  rw [norm_div, norm_circleMap_zero, abs_of_pos hρ]

include hρ hτ

theorem reflectedCircle_mem (t : ℝ) : τ / circleMap 0 ρ t ∈ Metric.ball (0 : ℂ) 1 := by
  simp only [Metric.mem_ball, dist_zero_right]
  rw [reflectedCircle_norm τ hρ]
  exact (div_lt_one hρ).mpr hτ

theorem angularWeightValue_continuous : Continuous (angularWeightValue a j τ ρ) := by
  have hn (t : ℝ) : circleMap 0 ρ t ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [norm_circleMap_zero, abs_of_pos hρ]
    exact ne_of_gt hρ
  have hc : Continuous (fun t => τ / circleMap 0 ρ t) :=
    continuous_const.div (continuous_circleMap 0 ρ) hn
  exact (continuous_const.mul hc).mul
    ((coefficientFunction_holomorphic a j).continuousOn.comp_continuous hc
      (reflectedCircle_mem τ hρ hτ))

theorem angularWeightValue_bound (t : ℝ) :
    ‖angularWeightValue a j τ ρ t‖ ≤
      (2 * Real.pi)⁻¹ * (‖τ‖ / ρ) * (‖a‖ / (1 - ‖τ‖ / ρ)) := by
  have hr : ‖τ‖ / ρ < 1 := (div_lt_one hρ).mpr hτ
  have hf := coefficientFunction_norm a j
    (z := τ / circleMap 0 ρ t) (by rw [reflectedCircle_norm τ hρ]; exact hr)
  rw [reflectedCircle_norm τ hρ] at hf
  rw [angularWeightValue, norm_mul, norm_mul]
  have hc : ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi := by
    norm_cast
    exact abs_of_pos (by positivity)
  rw [norm_inv, hc, reflectedCircle_norm τ hρ]
  exact mul_le_mul_of_nonneg_left hf (by positivity)

def angularWeight : AngularFunctions :=
  BoundedContinuousFunction.ofNormedAddCommGroup (angularWeightValue a j τ ρ)
    (angularWeightValue_continuous a j τ hρ hτ)
    ((2 * Real.pi)⁻¹ * (‖τ‖ / ρ) * (‖a‖ / (1 - ‖τ‖ / ρ)))
    (angularWeightValue_bound a j τ hρ hτ)

theorem angularWeight_norm : ‖angularWeight a j τ hρ hτ‖ ≤
    (2 * Real.pi)⁻¹ * (‖τ‖ / ρ) * (‖a‖ / (1 - ‖τ‖ / ρ)) := by
  apply BoundedContinuousFunction.norm_ofNormedAddCommGroup_le
  have hr : 0 < 1 - ‖τ‖ / ρ := sub_pos.mpr ((div_lt_one hρ).mpr hτ)
  positivity

/-- On a fixed half-radius parameter disk the contour weights have a
uniform first-order bound; the constant does not depend on τ. -/
theorem angularWeight_norm_linear (hsmall : ‖τ‖ ≤ ρ / 2) :
    ‖angularWeight a j τ hρ hτ‖ ≤ (‖a‖ / (Real.pi * ρ)) * ‖τ‖ := by
  have hr : 0 < 1 - ‖τ‖ / ρ := sub_pos.mpr ((div_lt_one hρ).mpr hτ)
  have hhalf : ‖τ‖ / ρ ≤ 1 / 2 := (div_le_iff₀ hρ).mpr (by linarith)
  have hb : ‖a‖ / (1 - ‖τ‖ / ρ) ≤ 2 * ‖a‖ := by
    apply (div_le_iff₀ hr).mpr
    nlinarith [norm_nonneg a]
  calc
    _ ≤ (2 * Real.pi)⁻¹ * (‖τ‖ / ρ) * (‖a‖ / (1 - ‖τ‖ / ρ)) :=
      angularWeight_norm a j τ hρ hτ
    _ ≤ (2 * Real.pi)⁻¹ * (‖τ‖ / ρ) * (2 * ‖a‖) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by field_simp

end ArithCoh.Jorgenson.Degeneration.Fay
