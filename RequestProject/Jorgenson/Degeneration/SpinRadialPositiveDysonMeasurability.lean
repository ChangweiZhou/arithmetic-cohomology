module
public import RequestProject.Jorgenson.Degeneration.SpinRadialPositiveDysonSeries

/-! Joint space-time measurability of the actual convergent positive series. -/
@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
namespace ArithCoh.Jorgenson.Degeneration.Spin

theorem radialGaussianKernel_nonpos_time {t : ℝ} (ht : t ≤ 0) (x y : ℝ) :
    radialGaussianKernel t x y = 0 := by
  simp [radialGaussianKernel,ProbabilityTheory.gaussianPDFReal,radialGaussianVariance,
    Real.toNNReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by norm_num : (0 : ℝ) ≤ 2) ht)]

theorem radialPositiveDysonTerm_nonpos_time (ℓ k : ℝ) (n : ℕ)
    {t : ℝ} (ht : t ≤ 0) (x y : ℝ) : radialPositiveDysonTerm ℓ k n t x y = 0 := by
  induction n generalizing t x y with
  | zero => exact radialGaussianKernel_nonpos_time ht x y
  | succ n hn =>
    change t * (∫ u in Ioo (0 : ℝ) 1, ∫ z, _) = 0
    have he : (∫ u in Ioo (0 : ℝ) 1, ∫ z,
        radialGaussianKernel (t * (1 - u)) x z * radialPositiveWeight ℓ k z *
          radialPositiveDysonTerm ℓ k n (t * u) z y) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      simp_rw [hn (mul_nonpos_of_nonpos_of_nonneg ht hu.1.le)]
      simp
    rw [he,mul_zero]

theorem radialPositiveDysonTerm_summable_all_time (ℓ k : ℝ) (hℓ : ℓ ≠ 0) (t x y : ℝ) :
    Summable (fun n : ℕ => radialPositiveDysonTerm ℓ k n t x y) := by
  by_cases ht : 0 < t
  · exact radialPositiveDysonTerm_summable ℓ k hℓ ht x y
  · simp_rw [radialPositiveDysonTerm_nonpos_time ℓ k _ (le_of_not_gt ht)]
    exact summable_zero

theorem radialPositiveDysonKernel_measurable (ℓ k : ℝ) (hℓ : ℓ ≠ 0) :
    Measurable (fun p : ℝ × ℝ × ℝ => radialPositiveDysonKernel ℓ k p.1 p.2.1 p.2.2) := by
  have hs : Measurable (fun p : ℝ × ℝ × ℝ => ∑' n : ℕ, radialPositiveDysonTerm ℓ k n p.1 p.2.1 p.2.2) := by
    apply measurable_of_tendsto_metrizable
      (fun j => Finset.measurable_sum (Finset.range j) (fun n _ => radialPositiveDysonTerm_measurable ℓ k hℓ n))
    apply tendsto_pi_nhds.mpr
    intro p
    exact (radialPositiveDysonTerm_summable_all_time ℓ k hℓ p.1 p.2.1 p.2.2).hasSum.tendsto_sum_nat
  exact ((measurable_const.mul measurable_fst).exp).mul hs

theorem radialPositiveDysonKernel_spatial_measurable (ℓ k : ℝ) (hℓ : ℓ ≠ 0) (t : ℝ) :
    Measurable (fun p : ℝ × ℝ => radialPositiveDysonKernel ℓ k t p.1 p.2) :=
  (radialPositiveDysonKernel_measurable ℓ k hℓ).comp (measurable_const.prodMk measurable_id)

end ArithCoh.Jorgenson.Degeneration.Spin
