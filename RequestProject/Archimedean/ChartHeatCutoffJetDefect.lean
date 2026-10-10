module

public import RequestProject.Archimedean.ChartHeatGaussianJetTail
public import Mathlib.MeasureTheory.Integral.Prod

/-! Absolute control of the defect introduced by a bounded, possibly
nonradial cutoff. Odd cancellation is applied only to the full-plane jet;
the removed part is estimated by an actual Gaussian tail. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace ArithCoh.Archimedean

/-- A genuine product-measure cutoff-defect integral. No symmetry of the
cutoff is required. The time profile is retained as an integrable function. -/
theorem chartHeatCutoffJetDefect_integrable_bound
    {a L : ℝ} (ha : 0 < a) (hL : 0 ≤ L) (N : ℕ)
    {T : ℝ → ℝ} (hT : IntegrableOn T (Ioo (0 : ℝ) 1))
    (hTpos : ∀ v ∈ Ioo (0 : ℝ) 1, 0 ≤ T v)
    {F γ : ℝ × ℂ → ℂ}
    (hF : ∀ v ∈ Ioo (0 : ℝ) 1, ∀ r : ℂ,
      ‖F (v, r)‖ ≤ T v * ((1 + ‖r‖) ^ N * Real.exp (-a * ‖r‖ ^ 2)))
    (hγ : ∀ v ∈ Ioo (0 : ℝ) 1, ∀ r : ℂ, ‖γ (v, r)‖ ≤ 1)
    (hγone : ∀ v ∈ Ioo (0 : ℝ) 1, ∀ r : ℂ,
      γ (v, r) ≠ 1 → L ≤ ‖r‖)
    (hmeas : AEStronglyMeasurable (fun q => (γ q - 1) * F q)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod volume)) :
    Integrable (fun q => (γ q - 1) * F q)
        ((volume.restrict (Ioo (0 : ℝ) 1)).prod volume) ∧
      ‖∫ v in Ioo (0 : ℝ) 1, ∫ r : ℂ, (γ (v, r) - 1) * F (v, r)‖ ≤
        2 * Real.exp (-(a / 2) * L ^ 2) * (∫ v in Ioo (0 : ℝ) 1, T v) *
          (chartHeatGaussianPolynomialConstant (a / 2) N * (2 * Real.pi / (a / 2))) := by
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  let P : ℂ → ℝ := fun r => (1 + ‖r‖) ^ N * Real.exp (-(a / 2) * ‖r‖ ^ 2)
  let E := Real.exp (-(a / 2) * L ^ 2)
  let D : ℝ × ℂ → ℂ := fun q => (γ q - 1) * F q
  have ha2 : 0 < a / 2 := by positivity
  have hP : Integrable P := integrable_chartHeatGaussian_one_add_norm_pow ha2 N
  have hmajor : Integrable (fun q : ℝ × ℂ => (2 * E * T q.1) * P q.2)
      (μ.prod volume) := (hT.const_mul (2 * E)).mul_prod hP
  have hpoint : ∀ v ∈ Ioo (0 : ℝ) 1, ∀ r : ℂ,
      ‖D (v, r)‖ ≤ (2 * E * T v) * P r := by
    intro v hv r
    by_cases heq : γ (v, r) = 1
    · simp only [D, heq, sub_self, zero_mul, norm_zero]
      exact mul_nonneg (mul_nonneg (by dsimp [E]; positivity) (hTpos v hv))
        (by dsimp [P]; positivity)
    · have hnorm : ‖γ (v, r) - 1‖ ≤ 2 := by
        calc
          _ ≤ ‖γ (v, r)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ ≤ 1 + 1 := by
            rw [norm_one]
            linarith only [hγ v hv r]
          _ = 2 := by norm_num
      have htail := chartHeatGaussianPolynomial_tail_pointwise ha hL N (hγone v hv r heq)
      calc
        _ = ‖γ (v, r) - 1‖ * ‖F (v, r)‖ := norm_mul _ _
        _ ≤ 2 * (T v * ((1 + ‖r‖) ^ N * Real.exp (-a * ‖r‖ ^ 2))) :=
          mul_le_mul hnorm (hF v hv r) (norm_nonneg _) (by norm_num)
        _ ≤ 2 * (T v * (E * P r)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htail (hTpos v hv)) (by norm_num)
        _ = _ := by ring
  have hvAE : ∀ᵐ q : ℝ × ℂ ∂μ.prod volume, q.1 ∈ Ioo (0 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  have hdom : ∀ᵐ q : ℝ × ℂ ∂μ.prod volume, ‖D q‖ ≤ (2 * E * T q.1) * P q.2 := by
    filter_upwards [hvAE] with q hq
    exact hpoint q.1 hq q.2
  have hD : Integrable D (μ.prod volume) := hmajor.mono' hmeas hdom
  have hTint : 0 ≤ ∫ v in Ioo (0 : ℝ) 1, T v :=
    integral_nonneg_of_ae (ae_restrict_of_forall_mem measurableSet_Ioo hTpos)
  refine ⟨hD, ?_⟩
  calc
    _ = ‖∫ q : ℝ × ℂ, D q ∂μ.prod volume‖ := by rw [integral_prod D hD]
    _ ≤ ∫ q : ℝ × ℂ, ‖D q‖ ∂μ.prod volume := norm_integral_le_integral_norm _
    _ ≤ ∫ q : ℝ × ℂ, (2 * E * T q.1) * P q.2 ∂μ.prod volume :=
      integral_mono_ae hD.norm hmajor hdom
    _ = (2 * E * (∫ v in Ioo (0 : ℝ) 1, T v)) * (∫ r : ℂ, P r) := by
      rw [integral_prod_mul (fun v : ℝ => 2 * E * T v) P, integral_const_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (integral_chartHeatGaussian_one_add_norm_pow_le ha2 N)
      (mul_nonneg (by dsimp [E]; positivity) hTint)

/-- A cutoff equal to one at distance less than d has its normalized defect
outside radius d/ε, uniformly at both time endpoints. -/
theorem chartHeatCutoffJetDefect_radius {d ε v : ℝ} (hε : 0 < ε) {r : ℂ}
    (hdist : d ≤ ‖(ε * Real.sqrt (v * (1 - v))) • r‖) :
    d / ε ≤ ‖r‖ := by
  apply (div_le_iff₀ hε).mpr
  have hq := chartHeatNormalizedSpatialScale_le_one v
  have hqr := mul_le_mul_of_nonneg_right hq (norm_nonneg r)
  have hεqr := mul_le_mul_of_nonneg_left hqr hε.le
  have hnorm : ‖(ε * Real.sqrt (v * (1 - v))) • r‖ =
      ε * (Real.sqrt (v * (1 - v)) * ‖r‖) := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hε,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    ring
  rw [hnorm] at hdist
  simpa only [one_mul, mul_one, mul_comm] using hdist.trans hεqr

end ArithCoh.Archimedean
