module

public import RequestProject.Archimedean.ChartHeatSecondGaussianEnergy
public import RequestProject.Archimedean.ChartHeatScalarExponentialTaylor
public import RequestProject.Archimedean.ChartHeatMetricBounds

/-! Actual metric variation of the combined three-Gaussian exponent.
All interpolated exponents retain the same positive compact metric bound. -/

@[expose] public noncomputable section

open TopologicalSpace Set Metric
open scoped ContDiff

namespace ArithCoh.Archimedean

def chartHeatSecondMetricExponential (A : ℂ → ℝ) (x : ℂ)
    (ε u v w : ℝ) (p q : ℂ) : ℝ :=
  Real.exp (-(A (x + ε • p) * (‖p‖ ^ 2 / u) +
    A (x + ε • q) * (‖p - q‖ ^ 2 / v) + A x * (‖q‖ ^ 2 / w)))

theorem exists_chartHeatSecondExponentialVariationBound
    {Ω : Opens ℂ} {A H : ℂ → ℝ} (hA : ContDiffOn ℝ ∞ A Ω)
    (hH : ContDiffOn ℝ ∞ H Ω) (hApos : ∀ z ∈ Ω, 0 < A z)
    (hHpos : ∀ z ∈ Ω, 0 < H z) {z₀ : ℂ} {R : ℝ}
    (hKΩ : closedBall z₀ R ⊆ Ω) :
    ∃ α > 0, ∃ C ≥ 0, ∀ x ∈ closedBall z₀ R, ∀ ε : ℝ, 0 < ε →
      ∀ u v w : ℝ, 0 < u → 0 < v → 0 < w → u ≤ 1 → w ≤ 1 →
      ∀ p q : ℂ, x + ε • p ∈ closedBall z₀ R → x + ε • q ∈ closedBall z₀ R →
      chartHeatSecondMetricExponential A x ε u v w p q ≤
          Real.exp (-α * chartHeatSecondGaussianEnergy u v w p q) ∧
        |chartHeatSecondMetricExponential A x ε u v w p q -
          Real.exp (-A x * chartHeatSecondGaussianEnergy u v w p q)| ≤
          C * ε * (1 + Real.sqrt (chartHeatSecondGaussianEnergy u v w p q)) ^ 3 *
            Real.exp (-α * chartHeatSecondGaussianEnergy u v w p q) := by
  obtain ⟨α, hα, Amax, hαmax, hAb⟩ := exists_positive_chart_weight_bounds
    hA.continuousOn hApos (isCompact_closedBall z₀ R) hKΩ
  obtain ⟨M, hM, hMb⟩ := exists_chartHeatMetricJetBounds hA hH hHpos hKΩ
  have hM0 : 0 ≤ M := by linarith
  have hDA (z : ℂ) (hz : z ∈ closedBall z₀ R) : DifferentiableAt ℝ A z :=
    (hA.contDiffAt (Ω.isOpen.mem_nhds (hKΩ hz))).differentiableAt (by simp)
  refine ⟨α, hα, 2 * M, by positivity, ?_⟩
  intro x hx ε hε u v w hu hv hw hu1 hw1 p q hp hq
  let E := chartHeatSecondGaussianEnergy u v w p q
  let F := A (x + ε • p) * (‖p‖ ^ 2 / u) +
    A (x + ε • q) * (‖p - q‖ ^ 2 / v) + A x * (‖q‖ ^ 2 / w)
  obtain ⟨hE, hEu, hEv, hEw⟩ := chartHeatSecondGaussianEnergy_components hu hv hw p q
  obtain ⟨hpE, hqE, hdE, hwE⟩ := chartHeatSecondGaussianEnergy_norms hu hv hw hu1 hw1 p q
  have hF : α * E ≤ F := by
    dsimp only [E, F, chartHeatSecondGaussianEnergy]
    calc
      _ = α * (‖p‖ ^ 2 / u) + α * (‖p - q‖ ^ 2 / v) + α * (‖q‖ ^ 2 / w) := by ring
      _ ≤ _ := add_le_add
        (add_le_add (mul_le_mul_of_nonneg_right (hAb _ hp).1 (by positivity))
          (mul_le_mul_of_nonneg_right (hAb _ hq).1 (by positivity)))
        (mul_le_mul_of_nonneg_right (hAb x hx).1 (by positivity))
  have hbase : α * E ≤ A x * E := mul_le_mul_of_nonneg_right (hAb x hx).1 hE
  have hLip (r : ℂ) (hr : x + ε • r ∈ closedBall z₀ R) :
      |A (x + ε • r) - A x| ≤ M * ε * ‖r‖ := by
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le hDA
      (fun z hz => (hMb z hz).2.1) (convex_closedBall z₀ R) hx hr
    simpa only [Real.norm_eq_abs, add_sub_cancel_left, norm_smul, abs_of_pos hε,
      mul_assoc] using h
  have hid : F - A x * E =
      (A (x + ε • p) - A x) * (‖p‖ ^ 2 / u) +
        (A (x + ε • q) - A x) * (‖p - q‖ ^ 2 / v) := by
    dsimp only [F, E, chartHeatSecondGaussianEnergy]
    ring
  have hdiff : |F - A x * E| ≤ 2 * M * ε * (1 + Real.sqrt E) ^ 3 := by
    rw [hid]
    calc
      _ ≤ |(A (x + ε • p) - A x) * (‖p‖ ^ 2 / u)| +
          |(A (x + ε • q) - A x) * (‖p - q‖ ^ 2 / v)| := abs_add_le _ _
      _ = |A (x + ε • p) - A x| * (‖p‖ ^ 2 / u) +
          |A (x + ε • q) - A x| * (‖p - q‖ ^ 2 / v) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖p‖ ^ 2 / u),
          abs_of_nonneg (by positivity : 0 ≤ ‖p - q‖ ^ 2 / v)]
      _ ≤ (M * ε * ‖p‖) * (‖p‖ ^ 2 / u) +
          (M * ε * ‖q‖) * (‖p - q‖ ^ 2 / v) := by gcongr <;> apply hLip <;> assumption
      _ ≤ (M * ε * Real.sqrt E) * E + (M * ε * Real.sqrt E) * E := by gcongr
      _ = (2 * M * ε) * (Real.sqrt E) ^ 3 := by
        calc
          _ = (2 * M * ε) * (Real.sqrt E * E) := by ring
          _ = _ := congrArg (fun z : ℝ => (2 * M * ε) * z) (by
            calc
              Real.sqrt E * E = Real.sqrt E * (Real.sqrt E) ^ 2 := by rw [Real.sq_sqrt hE]
              _ = (Real.sqrt E) ^ 3 := by ring)
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Real.sqrt_nonneg E) (by linarith) 3) (by positivity)
  refine ⟨?_, ?_⟩
  · change Real.exp (-F) ≤ Real.exp (-α * E)
    apply Real.exp_le_exp.mpr
    nlinarith
  · have h := chartHeatScalarExponential_sub_le (k := 1) zero_le_one hbase hF
    simp only [one_mul, neg_mul] at h
    change |Real.exp (-F) - Real.exp (-A x * E)| ≤ _
    calc
      _ ≤ Real.exp (-α * E) * |F - A x * E| := by simpa only [neg_mul] using h
      _ ≤ Real.exp (-α * E) * (2 * M * ε * (1 + Real.sqrt E) ^ 3) :=
        mul_le_mul_of_nonneg_left hdiff (Real.exp_nonneg _)
      _ = _ := by ring

end ArithCoh.Archimedean
