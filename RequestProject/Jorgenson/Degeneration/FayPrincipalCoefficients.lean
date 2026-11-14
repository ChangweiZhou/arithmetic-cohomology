module

public import RequestProject.Jorgenson.Degeneration.FayContourCoefficients
public import Mathlib.Analysis.Analytic.Binomial
public import Mathlib.Analysis.Analytic.Uniqueness

/-! # The principal part of the fixed third-kind Cauchy kernel

The coefficients are computed from actual circle integrals by uniqueness of
holomorphic power series. This is the singular term required in neck matching.
-/

@[expose] public noncomputable section

open Set Topology Complex

namespace ArithCoh.Jorgenson.Degeneration.Fay

theorem circleCoefficient_eq_cauchySeries (f : ℂ → ℂ) (ρ : ℝ) (hρ : 0 ≤ ρ) (n : ℕ) :
    circleCoefficient f ρ n = cauchyPowerSeries f 0 ρ n (fun _ => 1) := by
  rw [cauchyPowerSeries_apply]
  unfold circleCoefficient
  congr 1
  apply circleIntegral.integral_congr hρ
  intro w hw
  simp only [sub_zero, smul_eq_mul, div_eq_mul_inv, pow_succ]
  ring

/-- Any known local holomorphic power series has the actual circle
coefficients on a disk where the function is holomorphic up to the boundary. -/
theorem circleCoefficient_eq_series {f : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ}
    (ρ : ℝ) (hρ : 0 < ρ) (hd : DifferentiableOn ℂ f (Metric.closedBall 0 ρ))
    (hp : HasFPowerSeriesAt f p 0) (n : ℕ) :
    circleCoefficient f ρ n = p n (fun _ => 1) := by
  have hc := hd.hasFPowerSeriesOnBall (R := ⟨ρ, hρ.le⟩) hρ
  have he := hc.hasFPowerSeriesAt.eq_formalMultilinearSeries hp
  rw [circleCoefficient_eq_cauchySeries _ ρ hρ.le]
  exact congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p n (fun _ => 1)) he

theorem reciprocal_differentiableOn (z : ℂ) (ρ : ℝ) (hz : ρ < ‖z‖) :
    DifferentiableOn ℂ (fun w : ℂ => (z - w)⁻¹) (Metric.closedBall 0 ρ) := by
  apply ((differentiableOn_const z).sub differentiableOn_id).inv
  intro w hw
  apply sub_ne_zero.mpr
  intro he
  change z = w at he
  have hb : ‖w‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
  rw [← he] at hb
  exact (not_le_of_gt hz) hb

theorem reciprocal_hasFPowerSeriesAt {z : ℂ} (hz : z ≠ 0) :
    HasFPowerSeriesAt (fun w : ℂ => (z - w)⁻¹)
      (FormalMultilinearSeries.ofScalars ℂ (fun n => (z ^ (n + 1))⁻¹)) 0 := by
  simpa using (one_div_sub_pow_hasFPowerSeriesOnBall_zero 0 hz).hasFPowerSeriesAt

theorem circleCoefficient_reciprocal (z : ℂ) (ρ : ℝ) (hρ : 0 < ρ) (hz : ρ < ‖z‖) (n : ℕ) :
    circleCoefficient (fun w => (z - w)⁻¹) ρ n = z⁻¹ ^ (n + 1) := by
  have hn : z ≠ 0 := norm_pos_iff.mp (hρ.trans hz)
  have h := circleCoefficient_eq_series ρ hρ (reciprocal_differentiableOn z ρ hz)
    (reciprocal_hasFPowerSeriesAt hn) n
  simpa [FormalMultilinearSeries.ofScalars_apply_eq, inv_pow] using h

/-- Removing the fixed reference pole removes precisely the constant
coefficient. Every positive pole-variable coefficient is unchanged. -/
theorem circleCoefficient_regularizedPrincipal (z : ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (hz : ρ < ‖z‖) (n : ℕ) :
    circleCoefficient (fun w => (z - w)⁻¹ - z⁻¹) ρ (n + 1) = z⁻¹ ^ (n + 2) := by
  have hn : z ≠ 0 := norm_pos_iff.mp (hρ.trans hz)
  have hd := (reciprocal_differentiableOn z ρ hz).sub (differentiableOn_const z⁻¹)
  have hp := (reciprocal_hasFPowerSeriesAt hn).sub
    (hasFPowerSeriesAt_const (𝕜 := ℂ) (E := ℂ) (e := (0 : ℂ)) (c := z⁻¹))
  have h := circleCoefficient_eq_series ρ hρ hd hp (n + 1)
  simpa [FormalMultilinearSeries.ofScalars_apply_eq,
    constFormalMultilinearSeries_apply_of_nonzero, inv_pow, Nat.add_assoc] using h

/-- The singular part of the actual contour correction is exactly the
reflected disk tail in the Laurent neck coefficient. -/
theorem regularizedPrincipal_correction (m : AngularFunctions) (a : CoeffSpace)
    (j : Fin 2) (τ z : ℂ) (ρ : ℝ) (hρ : 0 < ρ) (hτ : ‖τ‖ < ρ) (hz : ρ < ‖z‖)
    (hm : ∀ t, (z - circleMap 0 ρ t)⁻¹ - z⁻¹ = m t) :
    weightedIntegralCLM m (angularWeight a j τ hρ hτ) =
      (τ / z ^ 2) * coefficientFunction a j (τ / z) := by
  rw [weightedIntegral_angularWeight (fun w => (z - w)⁻¹ - z⁻¹) m a j τ ρ hρ hτ hm]
  simp_rw [circleCoefficient_regularizedPrincipal z ρ hρ hz]
  rw [coefficientFunction_eq_tsum, ← tsum_mul_left]
  apply tsum_congr
  intro n
  simp only [div_eq_mul_inv, inv_pow, mul_pow, pow_add, pow_one]
  ring


end ArithCoh.Jorgenson.Degeneration.Fay
