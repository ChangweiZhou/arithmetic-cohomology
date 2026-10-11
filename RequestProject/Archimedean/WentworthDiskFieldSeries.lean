module

public import RequestProject.Archimedean.WentworthDiskFourierField
public import RequestProject.Archimedean.WentworthCircleDiskModes

set_option autoImplicit false

/-! The constructed interior harmonic field is the actual two-sided sum of
the original harmonic disk polynomials, including exactly one constant mode. -/

@[expose] public noncomputable section
namespace ArithCoh.Archimedean.WentworthCircle
open scoped ComplexConjugate
attribute [-simp] coeff_eq_integral

theorem diskMode_neg_nat (n : ℕ) (ε : ℝ) (z : ℂ) :
    diskMode (-(n : ℤ)) ε z = conj ((z / ε) ^ n) := by
  cases n with
  | zero => simp [diskMode]
  | succ n => rfl

/-- Pointwise convergence of all signed geometric disk modes to the actual
interior field, for arbitrary original boundary L² data. -/
theorem diskFourierField_hasSum (f : H) (ε : ℝ) (hε : 0 < ε)
    (z : ℂ) (hz : ‖z‖ < ε) :
    HasSum (fun n : ℤ => coeff f n * diskMode n ε z) (diskFourierField f ε z) := by
  have hz' : ‖z / (ε : ℂ)‖ < 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε]
    exact (div_lt_one hε).mpr hz
  have hpz : z / (ε : ℂ) ∈ Metric.eball (0 : ℂ) (positiveDiskSeries f).radius := by
    simp only [Metric.mem_eball, edist_dist, dist_zero_right]
    exact (ENNReal.ofReal_lt_one.mpr hz').trans_le (positiveDiskSeries_radius f)
  have hnz : z / (ε : ℂ) ∈ Metric.eball (0 : ℂ) (negativeDiskSeries f).radius := by
    simp only [Metric.mem_eball, edist_dist, dist_zero_right]
    exact (ENNReal.ofReal_lt_one.mpr hz').trans_le (negativeDiskSeries_radius f)
  have hp : HasSum (fun n : ℕ => coeff f (n : ℤ) * diskMode (n : ℤ) ε z)
      ((positiveDiskSeries f).sum (z / ε)) := by
    simpa only [positiveDiskSeries, FormalMultilinearSeries.ofScalars_apply_eq,
      smul_eq_mul, diskMode] using (positiveDiskSeries f).hasSum hpz
  have hn : HasSum (fun n : ℕ => coeff f (-(n : ℤ)) * diskMode (-(n : ℤ)) ε z)
      (conj ((negativeDiskSeries f).sum (z / ε))) := by
    simpa only [negativeDiskSeries, FormalMultilinearSeries.ofScalars_apply_eq,
      smul_eq_mul, map_mul, starRingEnd_self_apply, diskMode_neg_nat] using
      Complex.hasSum_conj'.mpr ((negativeDiskSeries f).hasSum hnz)
  have hzero : coeff f 0 * diskMode 0 ε z = coeff f 0 := by
    simp only [diskMode, pow_zero, mul_one]
  simpa only [hzero, sub_eq_add_neg, diskFourierField] using
    hp.of_nat_of_neg (f := fun n : ℤ => coeff f n * diskMode n ε z) hn

end ArithCoh.Archimedean.WentworthCircle
end
