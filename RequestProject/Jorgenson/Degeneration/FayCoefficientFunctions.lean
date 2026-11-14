module

public import RequestProject.Jorgenson.Degeneration.FaySewingFamily
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Analytic.ChangeOrigin

/-! # Holomorphic disk functions reconstructed from the sewn coefficients

The actual bounded coefficient solutions define holomorphic functions on
the unit disks. Their operator error bounds transfer to pointwise and
uniform interior disk bounds. This is the analytic reconstruction needed
before the neck coefficients can be glued to fixed-surface differentials.
-/

@[expose] public noncomputable section

open Set Topology
open scoped ENNReal NNReal

namespace ArithCoh.Jorgenson.Degeneration.Fay

def coefficientSeries (a : CoeffSpace) (j : Fin 2) : FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ (fun n => a (j, n))

def coefficientFunction (a : CoeffSpace) (j : Fin 2) : ℂ → ℂ := (coefficientSeries a j).sum

theorem coefficientSeries_radius (a : CoeffSpace) (j : Fin 2) : (1 : ℝ≥0∞) ≤ (coefficientSeries a j).radius := by
  apply (coefficientSeries a j).le_radius_of_bound ‖a‖ (r := (1 : ℝ≥0))
  intro n
  simpa only [coefficientSeries, FormalMultilinearSeries.ofScalars_norm, NNReal.coe_one,
    one_pow, mul_one] using a.norm_coe_le_norm (j, n)

theorem coefficientFunction_eq_tsum (a : CoeffSpace) (j : Fin 2) (z : ℂ) :
    coefficientFunction a j z = ∑' n, a (j, n) * z ^ n := by
  change FormalMultilinearSeries.ofScalarsSum (fun n => a (j, n)) z = _
  simpa only [smul_eq_mul] using FormalMultilinearSeries.ofScalars_sum_eq (fun n => a (j, n)) z

theorem coefficientFunction_holomorphic (a : CoeffSpace) (j : Fin 2) :
    DifferentiableOn ℂ (coefficientFunction a j) (Metric.ball 0 1) := by
  have hr : 0 < (coefficientSeries a j).radius := lt_of_lt_of_le (by norm_num) (coefficientSeries_radius a j)
  apply ((coefficientSeries a j).hasFPowerSeriesOnBall hr).analyticOnNhd.differentiableOn.mono
  intro z hz
  have hz' : z ∈ Metric.eball (0 : ℂ) (1 : ℝ≥0∞) := by
    simpa only [← ENNReal.coe_one, Metric.eball_coe, NNReal.coe_one] using hz
  exact lt_of_lt_of_le hz' (coefficientSeries_radius a j)

theorem coefficientFunction_summable (a : CoeffSpace) (j : Fin 2) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun n => a (j, n) * z ^ n) := by
  apply ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left ‖a‖).of_norm_bounded
  intro n
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (a.norm_coe_le_norm (j, n)) (by positivity)

theorem coefficientFunction_norm (a : CoeffSpace) (j : Fin 2) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖coefficientFunction a j z‖ ≤ ‖a‖ / (1 - ‖z‖) := by
  rw [coefficientFunction_eq_tsum]
  have h := tsum_of_norm_bounded (f := fun n : ℕ => a (j, n) * z ^ n) ((hasSum_geometric_of_lt_one (norm_nonneg z) hz).mul_left ‖a‖)
    (fun n => by
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_right (a.norm_coe_le_norm (j, n)) (by positivity))
  simpa only [div_eq_mul_inv] using h

theorem coefficientFunction_sub (a b : CoeffSpace) (j : Fin 2) {z : ℂ} (hz : ‖z‖ < 1) :
    coefficientFunction (a - b) j z = coefficientFunction a j z - coefficientFunction b j z := by
  simp only [coefficientFunction_eq_tsum]
  rw [← (coefficientFunction_summable a j hz).tsum_sub (coefficientFunction_summable b j hz)]
  apply tsum_congr
  intro n
  change (a (j, n) - b (j, n)) * z ^ n = a (j, n) * z ^ n - b (j, n) * z ^ n
  ring

/-- The actual sewn holomorphic regular tails differ from their seed by
an explicit first-order bound on every interior point of the disk. -/
theorem sewnFunction_error (K : KernelColumns) (a₀ : CoeffSpace) (τ : ℂ) (j : Fin 2)
    {z : ℂ} (hz : ‖z‖ < 1) :
    ‖coefficientFunction (K.solvedCoefficients a₀ τ) j z - coefficientFunction a₀ j z‖ ≤
      (8 * K.C * ‖τ‖ * ‖a₀‖) / (1 - ‖z‖) := by
  rw [← coefficientFunction_sub _ _ j hz]
  exact (coefficientFunction_norm _ j hz).trans
    ((div_le_div_iff_of_pos_right (by linarith : 0 < 1 - ‖z‖)).mpr (K.solvedCoefficients_error a₀ τ))

/-- Uniform first-order control on any fixed closed disk strictly inside
the marked coordinate disk. -/
theorem sewnFunction_uniform_error (K : KernelColumns) (a₀ : CoeffSpace) (τ : ℂ) (j : Fin 2)
    {r : ℝ} (hr : r < 1) {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖coefficientFunction (K.solvedCoefficients a₀ τ) j z - coefficientFunction a₀ j z‖ ≤
      (8 * K.C * ‖τ‖ * ‖a₀‖) / (1 - r) := by
  apply (sewnFunction_error K a₀ τ j (hz.trans_lt hr)).trans
  exact div_le_div_of_nonneg_left
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) K.nonneg_C) (norm_nonneg τ)) (norm_nonneg a₀))
    (by linarith : 0 < 1 - r) (by linarith : 1 - r ≤ 1 - ‖z‖)

end ArithCoh.Jorgenson.Degeneration.Fay
