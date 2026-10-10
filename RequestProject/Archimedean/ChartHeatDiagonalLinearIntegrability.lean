module

public import RequestProject.Archimedean.ChartHeatDiagonalCoefficientIntegrability
public import RequestProject.Archimedean.ChartHeatTimeConvolution
public import Mathlib.Tactic.LinearCombination

/-! Fresh narrowed consumer: the actual normalized split is staged separately.
 Genuine joint integrability and odd cancellation of the apparent
inverse-square-root diagonal term. The exact normalized numerator split
retains the finite metric-jet coefficient and the constructed error. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace ArithCoh.Archimedean

/-- The only remaining endpoint singularity of the linear term is integrable. -/
theorem chartHeatNormalizedLinearTimeFactor_le {v : ℝ} (hv : 0 < v) :
    Real.sqrt (v * (1 - v)) / v ≤ (Real.sqrt v)⁻¹ := by
  have hq : Real.sqrt (v * (1 - v)) ≤ Real.sqrt v := by
    apply Real.sqrt_le_sqrt
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (show 1 - v ≤ 1 by linarith) hv.le
  have hroot : Real.sqrt v / v = 1 / Real.sqrt v := by
    apply (div_eq_div_iff hv.ne' (Real.sqrt_pos.mpr hv).ne').mpr
    simpa only [one_mul, ← pow_two] using Real.sq_sqrt hv.le
  exact (div_le_div_of_nonneg_right hq hv.le).trans_eq (by simpa only [one_div] using hroot)

theorem norm_chartHeatNormalizedDiagonalLinearJet_le {A H : ℂ → ℝ} {x : ℂ}
    {M v : ℝ} (hM : 1 ≤ M) (hv : v ∈ Icc (0 : ℝ) 1)
    (ha : |A x| ≤ M) (hda : ‖fderiv ℝ A x‖ ≤ M)
    (hdda : ‖fderiv ℝ (fderiv ℝ A) x‖ ≤ M)
    (hd : ‖chartHeatLogMetricDerivative H x‖ ≤ M)
    (hdd : ‖fderiv ℝ (chartHeatLogMetricDerivative H) x‖ ≤ M) (r : ℂ) :
    ‖chartHeatNormalizedDiagonalLinearJet A H x v r‖ ≤
      2 * M ^ 2 * (1 + ‖r‖) ^ 3 * Real.exp (-A x * ‖r‖ ^ 2) := by
  have hE : chartHeatNormalizedDiagonalExponential (A x) (A x) v r =
      Real.exp (-A x * ‖r‖ ^ 2) := by
    unfold chartHeatNormalizedDiagonalExponential
    congr 1
    ring
  unfold chartHeatNormalizedDiagonalLinearJet
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hE, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right
    (chartHeatNormalizedAmplitudeJets_norm_le hM hv ha hda hdda hd hdd r).1
    (Real.exp_nonneg _)

/-- The complete apparent ε⁻¹ term in the normalized first correction. -/
def chartHeatFirstDiagonalLinearIntegrand (A H : ℂ → ℝ)
    (x : ℂ) (ε v : ℝ) (r : ℂ) : ℂ :=
  ((Real.sqrt (v * (1 - v)) / (Real.pi ^ 2 * H x * ε * v) : ℝ) : ℂ) *
    chartHeatNormalizedDiagonalLinearJet A H x v r

/-- Joint absolute integrability is proved from the actual pointwise metric
jets, the Gaussian moments, and the genuine half-power time integral. -/
theorem integrable_chartHeatFirstDiagonalLinearIntegrand {A H : ℂ → ℝ} {x : ℂ}
    (hA : 0 < A x) (hH : 0 < H x) {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun q : ℝ × ℂ => chartHeatFirstDiagonalLinearIntegrand A H x ε q.1 q.2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod volume) := by
  let M := 1 + |A x| + ‖fderiv ℝ A x‖ + ‖fderiv ℝ (fderiv ℝ A) x‖ +
    ‖chartHeatLogMetricDerivative H x‖ + ‖fderiv ℝ (chartHeatLogMetricDerivative H) x‖
  have hnonnegA := abs_nonneg (A x)
  have hnonnegDA := norm_nonneg (fderiv ℝ A x)
  have hnonnegDDA := norm_nonneg (fderiv ℝ (fderiv ℝ A) x)
  have hnonnegD := norm_nonneg (chartHeatLogMetricDerivative H x)
  have hnonnegDD := norm_nonneg (fderiv ℝ (chartHeatLogMetricDerivative H) x)
  have hM : 1 ≤ M := by dsimp [M]; linarith
  have hM0 : 0 ≤ M := by linarith
  have ha : |A x| ≤ M := by dsimp [M]; linarith
  have hda : ‖fderiv ℝ A x‖ ≤ M := by dsimp [M]; linarith
  have hdda : ‖fderiv ℝ (fderiv ℝ A) x‖ ≤ M := by dsimp [M]; linarith
  have hd : ‖chartHeatLogMetricDerivative H x‖ ≤ M := by dsimp [M]; linarith
  have hdd : ‖fderiv ℝ (chartHeatLogMetricDerivative H) x‖ ≤ M := by dsimp [M]; linarith
  let C := 2 * M ^ 2 / (Real.pi ^ 2 * H x * ε)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have htime : IntegrableOn (fun v : ℝ => C * (Real.sqrt v)⁻¹) (Ioo (0 : ℝ) 1) :=
    (integrableOn_chartHeatTime_inv_sqrt zero_lt_one).const_mul C
  have hspace := integrable_chartHeatGaussian_one_add_norm_pow hA 3
  have hmajor := htime.mul_prod hspace
  have hmeas : Measurable (fun q : ℝ × ℂ =>
      chartHeatFirstDiagonalLinearIntegrand A H x ε q.1 q.2) := by
    unfold chartHeatFirstDiagonalLinearIntegrand chartHeatNormalizedDiagonalLinearJet
      chartHeatNormalizedAmplitudeLinearJet chartHeatNormalizedDiagonalExponential
    fun_prop
  apply hmajor.mono' hmeas.aestronglyMeasurable
  have hvAE : ∀ᵐ q : ℝ × ℂ ∂(volume.restrict (Ioo (0 : ℝ) 1)).prod volume,
      q.1 ∈ Ioo (0 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  filter_upwards [hvAE] with q hq
  have hden : 0 < Real.pi ^ 2 * H x * ε := by positivity
  have hcoef : |Real.sqrt (q.1 * (1 - q.1)) / (Real.pi ^ 2 * H x * ε * q.1)| ≤
      (Real.pi ^ 2 * H x * ε)⁻¹ * (Real.sqrt q.1)⁻¹ := by
    rw [abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (mul_nonneg hden.le hq.1.le))]
    calc
      _ = (Real.pi ^ 2 * H x * ε)⁻¹ * (Real.sqrt (q.1 * (1 - q.1)) / q.1) := by
        field_simp [Real.pi_ne_zero, hH.ne', hε.ne', hq.1.ne']
        <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (chartHeatNormalizedLinearTimeFactor_le hq.1)
        (inv_nonneg.mpr hden.le)
  have hjet := norm_chartHeatNormalizedDiagonalLinearJet_le hM ⟨hq.1.le, hq.2.le⟩
    ha hda hdda hd hdd q.2
  unfold chartHeatFirstDiagonalLinearIntegrand
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ ((Real.pi ^ 2 * H x * ε)⁻¹ * (Real.sqrt q.1)⁻¹) *
        (2 * M ^ 2 * (1 + ‖q.2‖) ^ 3 * Real.exp (-A x * ‖q.2‖ ^ 2)) :=
      mul_le_mul hcoef hjet (norm_nonneg _) (by positivity)
    _ = _ := by dsimp [C]; ring

/-- Exact odd cancellation, paired above with genuine joint integrability. -/
theorem integral_chartHeatNormalizedDiagonalLinearJet (A H : ℂ → ℝ)
    (x : ℂ) (v : ℝ) :
    (∫ r : ℂ, chartHeatNormalizedDiagonalLinearJet A H x v r) = 0 := by
  have hi := integral_neg_eq_self
    (fun r : ℂ => chartHeatNormalizedDiagonalLinearJet A H x v r) volume
  simp_rw [chartHeatNormalizedDiagonalLinearJet_neg, integral_neg] at hi
  have hz : (2 : ℂ) * (∫ r : ℂ, chartHeatNormalizedDiagonalLinearJet A H x v r) = 0 := by
    linear_combination -hi
  exact (mul_eq_zero.mp hz).resolve_left (by norm_num)

theorem integral_chartHeatFirstDiagonalLinearIntegrand (A H : ℂ → ℝ)
    (x : ℂ) (ε : ℝ) :
    (∫ v in Ioo (0 : ℝ) 1, ∫ r : ℂ, chartHeatFirstDiagonalLinearIntegrand A H x ε v r) = 0 := by
  simp only [chartHeatFirstDiagonalLinearIntegrand, integral_const_mul,
    integral_chartHeatNormalizedDiagonalLinearJet, mul_zero, integral_zero]

end ArithCoh.Archimedean
