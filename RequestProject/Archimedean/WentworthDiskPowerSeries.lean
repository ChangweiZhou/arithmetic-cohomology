module

public import RequestProject.Archimedean.WentworthCircleFourier
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Analytic.ChangeOrigin

set_option autoImplicit false

/-! Actual holomorphic power series produced from arbitrary genuine circle L²
boundary data. Square summability bounds every coefficient, so both signed
halves converge throughout the unit disk. -/

@[expose] public noncomputable section
namespace ArithCoh.Archimedean.WentworthCircle
open scoped ENNReal ComplexConjugate
attribute [-simp] coeff_eq_integral

theorem coeff_norm_le (f : H) (n : ℤ) : ‖coeff f n‖ ≤ ‖f‖ := by
  simpa only [coeff, transform.norm_map] using
    lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) (transform f) n

/-- The nonnegative-frequency holomorphic series. -/
def positiveDiskSeries (f : H) : FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ (fun n : ℕ => coeff f (n : ℤ))

/-- Conjugating this holomorphic series yields the nonpositive-frequency half. -/
def negativeDiskSeries (f : H) : FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ (fun n : ℕ => conj (coeff f (-(n : ℤ))))

theorem positiveDiskSeries_radius (f : H) : 1 ≤ (positiveDiskSeries f).radius := by
  apply (positiveDiskSeries f).le_radius_of_bound ‖f‖ (r := 1)
  intro n
  simpa only [positiveDiskSeries, FormalMultilinearSeries.ofScalars_norm,
    NNReal.coe_one, one_pow, mul_one] using coeff_norm_le f (n : ℤ)

theorem negativeDiskSeries_radius (f : H) : 1 ≤ (negativeDiskSeries f).radius := by
  apply (negativeDiskSeries f).le_radius_of_bound ‖f‖ (r := 1)
  intro n
  simpa only [negativeDiskSeries, FormalMultilinearSeries.ofScalars_norm,
    NNReal.coe_one, one_pow, mul_one, Complex.norm_conj] using coeff_norm_le f (-(n : ℤ))

theorem positiveDiskSeries_analyticAt (f : H) (z : ℂ) (hz : ‖z‖ < 1) :
    AnalyticAt ℂ (positiveDiskSeries f).sum z := by
  apply (positiveDiskSeries f).analyticOnNhd
  simp only [Metric.mem_eball, edist_dist, dist_zero_right]
  exact (ENNReal.ofReal_lt_one.mpr hz).trans_le (positiveDiskSeries_radius f)

theorem negativeDiskSeries_analyticAt (f : H) (z : ℂ) (hz : ‖z‖ < 1) :
    AnalyticAt ℂ (negativeDiskSeries f).sum z := by
  apply (negativeDiskSeries f).analyticOnNhd
  simp only [Metric.mem_eball, edist_dist, dist_zero_right]
  exact (ENNReal.ofReal_lt_one.mpr hz).trans_le (negativeDiskSeries_radius f)

end ArithCoh.Archimedean.WentworthCircle
end
