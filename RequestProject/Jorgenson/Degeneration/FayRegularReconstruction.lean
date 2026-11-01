module

public import RequestProject.Jorgenson.Degeneration.FayPrincipalCoefficients

/-! # Recovering regular tails from actual Cauchy matching

Equality of all circle coefficients gives equality of holomorphic functions on
the disk. The infinite coefficient equation therefore determines an actual
regular tail once its Cauchy coefficients are computed from the fixed kernel.
-/

@[expose] public noncomputable section

open Set Topology Complex
open scoped ENNReal NNReal

namespace ArithCoh.Jorgenson.Degeneration.Fay

theorem regularFunction_eq_of_circleCoefficients (f : ℂ → ℂ) (a : CoeffSpace) (j : Fin 2)
    (hf : DifferentiableOn ℂ f (Metric.closedBall 0 1))
    (hcoeff : ∀ n, circleCoefficient f 1 n = a (j, n)) {z : ℂ} (hz : ‖z‖ < 1) :
    f z = coefficientFunction a j z := by
  have hp := hf.hasFPowerSeriesOnBall (R := (1 : ℝ≥0)) (by norm_num)
  have hm : z ∈ Metric.eball (0 : ℂ) (1 : ℝ≥0∞) := by
    simpa only [← ENNReal.coe_one, Metric.eball_coe, NNReal.coe_one,
      Metric.mem_ball, dist_zero_right] using hz
  have hs := hp.hasSum hm
  have ht : (fun n => cauchyPowerSeries f 0 1 n (fun _ => z)) =
      (fun n => a (j, n) * z ^ n) := by
    funext n
    rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff]
    change z ^ n * (cauchyPowerSeries f 0 1 n (fun _ => 1)) = _
    rw [← circleCoefficient_eq_cauchySeries f 1 (by norm_num), hcoeff n, mul_comm]
  change HasSum (fun n => cauchyPowerSeries f 0 1 n (fun _ => z)) (f (0 + z)) at hs
  rw [ht, zero_add] at hs
  rw [coefficientFunction_eq_tsum]
  exact hs.tsum_eq.symm

/-- The actual Neumann coefficient equation forces equality with the
regular exterior tail after its Cauchy coefficients have been computed. -/
theorem solvedRegularFunction_eq (K : KernelColumns) (a₀ : CoeffSpace) (τ : ℂ)
    (hτ : K.admissible τ) (j : Fin 2) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (Metric.closedBall 0 1))
    (hcoeff : ∀ n, circleCoefficient f 1 n =
      a₀ (j, n) + K.sewingOperator τ (K.solvedCoefficients a₀ τ) (j, n))
    {z : ℂ} (hz : ‖z‖ < 1) :
    f z = coefficientFunction (K.solvedCoefficients a₀ τ) j z := by
  apply regularFunction_eq_of_circleCoefficients f _ j hf _ hz
  intro n
  rw [hcoeff n]
  have he := congrArg (fun a : CoeffSpace => a (j, n)) (K.solvedCoefficients_equation a₀ τ hτ)
  exact he.symm

end ArithCoh.Jorgenson.Degeneration.Fay
