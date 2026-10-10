module

public import RequestProject.Archimedean.ChartHeatNormalizedAmplitudeBounds
public import RequestProject.Archimedean.ChartHeatGaussianPolynomialIntegrability
public import Mathlib.MeasureTheory.Integral.Prod

/-! Fresh import-narrowed consumer; the theorem bodies come from the preserved rescue.
No old acceptance receipt is inherited.

Absolute convergence of the actual first-correction coefficient integral.
The coefficient is built from finite derivatives of A,H at the base point;
no heat-kernel expansion or integrability hypothesis is supplied. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace ArithCoh.Archimedean

theorem norm_chartHeatNormalizedDiagonalQuadraticJet_le {A H : ℂ → ℝ} {x : ℂ}
    {M v : ℝ} (hM : 1 ≤ M) (hv : v ∈ Icc (0 : ℝ) 1)
    (ha : |A x| ≤ M) (hda : ‖fderiv ℝ A x‖ ≤ M)
    (hdda : ‖fderiv ℝ (fderiv ℝ A) x‖ ≤ M)
    (hd : ‖chartHeatLogMetricDerivative H x‖ ≤ M)
    (hdd : ‖fderiv ℝ (chartHeatLogMetricDerivative H) x‖ ≤ M) (r : ℂ) :
    ‖chartHeatNormalizedDiagonalQuadraticJet A H x v r‖ ≤
      4 * M ^ 3 * (1 + ‖r‖) ^ 6 * Real.exp (-A x * ‖r‖ ^ 2) := by
  let p := 1 + ‖r‖
  have hp : 1 ≤ p := by dsimp [p]; linarith [norm_nonneg r]
  have hrp : ‖r‖ ≤ p := by dsimp [p]; linarith
  have hM0 : 0 ≤ M := by linarith
  have hE : chartHeatNormalizedDiagonalExponential (A x) (A x) v r =
      Real.exp (-A x * ‖r‖ ^ 2) := by
    unfold chartHeatNormalizedDiagonalExponential
    congr 1
    ring
  obtain ⟨hU₁, hU₂⟩ := chartHeatNormalizedAmplitudeJets_norm_le hM hv ha hda hdda hd hdd r
  have hAr : |fderiv ℝ A x r| ≤ M * p := by
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ A x).le_opNorm r).trans (by gcongr)
  have hE₁ : ‖chartHeatNormalizedExponentialLinearJet A x v r‖ ≤
      M * p ^ 3 * Real.exp (-A x * ‖r‖ ^ 2) := by
    unfold chartHeatNormalizedExponentialLinearJet
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_mul,
      abs_of_nonneg hv.1, abs_pow, abs_of_nonneg (norm_nonneg r), hE,
      abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ 1 * (M * p) * p ^ 2 * Real.exp (-A x * ‖r‖ ^ 2) := by
        gcongr
        exact hv.2
      _ = _ := by ring
  unfold chartHeatNormalizedDiagonalQuadraticJet
  calc
    _ ≤ ‖chartHeatNormalizedAmplitudeQuadraticJet A H x v r‖ *
          Real.exp (-A x * ‖r‖ ^ 2) +
        ‖chartHeatNormalizedAmplitudeLinearJet A H x v r‖ *
          ‖chartHeatNormalizedExponentialLinearJet A x v r‖ := by
      simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, hE,
        abs_of_pos (Real.exp_pos _)] using norm_add_le
        (chartHeatNormalizedAmplitudeQuadraticJet A H x v r *
          (chartHeatNormalizedDiagonalExponential (A x) (A x) v r : ℂ))
        (chartHeatNormalizedAmplitudeLinearJet A H x v r *
          chartHeatNormalizedExponentialLinearJet A x v r)
    _ ≤ (2 * M ^ 2 * p ^ 4) * Real.exp (-A x * ‖r‖ ^ 2) +
        (2 * M ^ 2 * p ^ 3) * (M * p ^ 3 * Real.exp (-A x * ‖r‖ ^ 2)) := by gcongr
    _ = (2 * M ^ 2 * p ^ 4 + 2 * M ^ 3 * p ^ 6) * Real.exp (-A x * ‖r‖ ^ 2) := by ring
    _ ≤ (2 * M ^ 3 * p ^ 6 + 2 * M ^ 3 * p ^ 6) * Real.exp (-A x * ‖r‖ ^ 2) := by
      gcongr <;> first | exact hM | exact hp | norm_num
    _ = _ := by ring

/-- Absolute convergence of the genuine Gaussian/time integral defining c₁.
Only actual positivity at x is required here; all jet entries are the literal
finite Fréchet/Wirtinger derivatives at x. -/
theorem integrable_chartHeatFirstDiagonalConstantNormalized {A H : ℂ → ℝ} {x : ℂ}
    (hA : 0 < A x) (hH : 0 < H x) :
    Integrable (fun q : ℝ × ℂ =>
      (((1 - q.1) / (Real.pi ^ 2 * H x) : ℝ) : ℂ) *
        chartHeatNormalizedDiagonalQuadraticJet A H x q.1 q.2)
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
  let C := 4 * M ^ 3 / (Real.pi ^ 2 * H x)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hf : Continuous (fun q : ℝ × ℂ =>
      (((1 - q.1) / (Real.pi ^ 2 * H x) : ℝ) : ℂ) *
        chartHeatNormalizedDiagonalQuadraticJet A H x q.1 q.2) := by
    unfold chartHeatNormalizedDiagonalQuadraticJet chartHeatNormalizedAmplitudeQuadraticJet
      chartHeatNormalizedAmplitudeLinearJet chartHeatNormalizedExponentialLinearJet
      chartHeatNormalizedDiagonalExponential
    fun_prop
  have hmajor := ((integrable_chartHeatGaussian_one_add_norm_pow hA 6).const_mul C).comp_snd
    (volume.restrict (Ioo (0 : ℝ) 1))
  apply hmajor.mono' hf.aestronglyMeasurable
  have hv : ∀ᵐ q : ℝ × ℂ ∂(volume.restrict (Ioo (0 : ℝ) 1)).prod volume,
      q.1 ∈ Ioo (0 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  filter_upwards [hv] with q hq
  have hcoef : |(1 - q.1) / (Real.pi ^ 2 * H x)| ≤ (Real.pi ^ 2 * H x)⁻¹ := by
    rw [abs_div, abs_of_pos (by positivity : 0 < Real.pi ^ 2 * H x),
      abs_of_pos (sub_pos.mpr hq.2)]
    have hden : 0 < Real.pi ^ 2 * H x := by positivity
    simpa only [one_div] using div_le_div_of_nonneg_right
      (show 1 - q.1 ≤ 1 by linarith [hq.1]) hden.le
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ (Real.pi ^ 2 * H x)⁻¹ *
        (4 * M ^ 3 * (1 + ‖q.2‖) ^ 6 * Real.exp (-A x * ‖q.2‖ ^ 2)) :=
      mul_le_mul hcoef (norm_chartHeatNormalizedDiagonalQuadraticJet_le
        hM ⟨hq.1.le, hq.2.le⟩ ha hda hdda hd hdd q.2) (norm_nonneg _) (by positivity)
    _ = _ := by dsimp [C]; ring

end ArithCoh.Archimedean
