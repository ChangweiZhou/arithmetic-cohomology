module

public import RequestProject.Archimedean.ChartHeatNormalizedAmplitudeTaylor
public import RequestProject.Archimedean.ChartHeatExponentialMetricTaylor
public import RequestProject.Archimedean.ChartHeatNormalizedEndpointTime

/-! A cubic remainder for the actual normalized first-correction numerator.
The constants are constructed from smooth positive metrics on a compact disk. -/

@[expose] public noncomputable section

open TopologicalSpace Set Metric
open scoped ContDiff

namespace ArithCoh.Archimedean

theorem exists_chartHeatNormalizedNumeratorTaylorBound
    {Ω : Opens ℂ} {A H : ℂ → ℝ} (hA : ContDiffOn ℝ ∞ A Ω)
    (hH : ContDiffOn ℝ ∞ H Ω) (hApos : ∀ z ∈ Ω, 0 < A z)
    (hHpos : ∀ z ∈ Ω, 0 < H z) {z₀ : ℂ} {R : ℝ}
    (hKΩ : closedBall z₀ R ⊆ Ω) :
    ∃ α > 0, ∃ C ≥ 0, ∀ x ∈ closedBall z₀ R,
      ∀ v ∈ Icc (0 : ℝ) 1, ∀ r : ℂ, ∀ δ : ℝ,
      x + δ • r ∈ closedBall z₀ R →
      ‖chartHeatNormalizedDiagonalNumerator A H x v r δ -
        (δ : ℂ) * chartHeatNormalizedDiagonalLinearJet A H x v r -
        (δ : ℂ) ^ 2 * chartHeatNormalizedDiagonalQuadraticJet A H x v r‖ ≤
          C * |δ| ^ 3 * (1 + ‖r‖) ^ 10 * Real.exp (-α * ‖r‖ ^ 2) := by
  obtain ⟨a, ha, Amax, haAmax, hAb⟩ := exists_positive_chart_weight_bounds
    hA.continuousOn hApos (isCompact_closedBall z₀ R) hKΩ
  obtain ⟨β, hβ, CE, hCE, hExp⟩ :=
    exists_chartHeatExponentialMetricTaylorBound hA hApos hKΩ
  obtain ⟨CA, hCA, hAmp⟩ := exists_chartHeatNormalizedAmplitudeTaylorBound hA hH hHpos hKΩ
  obtain ⟨M, hM, hMb⟩ := exists_chartHeatMetricJetBounds hA hH hHpos hKΩ
  let α := min a β
  have hα : 0 < α := lt_min ha hβ
  have hM0 : 0 ≤ M := by linarith
  refine ⟨α, hα, CA + 6 * M ^ 2 * CE, by positivity, ?_⟩
  intro x hx v hv r δ hy
  let y := x + δ • r
  let p := 1 + ‖r‖
  let G := Real.exp (-α * ‖r‖ ^ 2)
  let U := chartHeatNormalizedAmplitude A H x v r δ
  let U₁ := chartHeatNormalizedAmplitudeLinearJet A H x v r
  let U₂ := chartHeatNormalizedAmplitudeQuadraticJet A H x v r
  let E : ℂ := chartHeatNormalizedDiagonalExponential (A x) (A y) v r
  let E₀ : ℂ := chartHeatNormalizedDiagonalExponential (A x) (A x) v r
  let E₁ := chartHeatNormalizedExponentialLinearJet A x v r
  have hr : 0 ≤ ‖r‖ := norm_nonneg r
  have hp : 1 ≤ p := by dsimp [p]; linarith
  have hp0 : 0 ≤ p := le_trans zero_le_one hp
  have hrp : ‖r‖ ≤ p := by dsimp [p]; linarith
  have hG : 0 ≤ G := Real.exp_nonneg _
  have hβG : Real.exp (-β * ‖r‖ ^ 2) ≤ G := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right a β)) (sq_nonneg _)
  have hEn : ‖E‖ ≤ G := by
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (show 0 < chartHeatNormalizedDiagonalExponential (A x) (A y) v r from
        Real.exp_pos _)]
    exact chartHeatNormalizedDiagonalExponential_le
      ((min_le_left a β).trans (hAb x hx).1)
      ((min_le_left a β).trans (hAb y hy).1) hv r
  obtain ⟨hAx, hDA, hDDA, hD, hDD⟩ := hMb x hx
  obtain ⟨hU₁, hU₂⟩ := chartHeatNormalizedAmplitudeJets_norm_le
    hM hv hAx hDA hDDA hD hDD r
  have hU : ‖U - (δ : ℂ) * U₁ - (δ : ℂ) ^ 2 * U₂‖ ≤
      CA * |δ| ^ 3 * p ^ 5 := hAmp x hx v hv r δ hy
  have hdist : ‖y - x‖ = |δ| * ‖r‖ := by
    simp only [y, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  obtain ⟨hEdiff, hEtaylor⟩ := hExp x hx y hy v hv r
  rw [hdist] at hEdiff hEtaylor
  have hEsub : ‖E - E₀‖ ≤ CE * |δ| * p ^ 3 * G := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    calc
      _ ≤ CE * ‖r‖ ^ 2 * Real.exp (-β * ‖r‖ ^ 2) * (|δ| * ‖r‖) := hEdiff
      _ = CE * |δ| * ‖r‖ ^ 3 * Real.exp (-β * ‖r‖ ^ 2) := by ring
      _ ≤ _ := by gcongr
  have hAδ : fderiv ℝ A x (y - x) = δ * fderiv ℝ A x r := by
    change fderiv ℝ A x ((x + δ • r) - x) = _
    rw [add_sub_cancel_left]
    simpa only [smul_eq_mul] using (fderiv ℝ A x).map_smul δ r
  have hE₁id : (δ : ℂ) * E₁ =
      (((-v * fderiv ℝ A x (y - x) * ‖r‖ ^ 2) *
        chartHeatNormalizedDiagonalExponential (A x) (A x) v r : ℝ) : ℂ) := by
    rw [hAδ]
    dsimp only [E₁, chartHeatNormalizedExponentialLinearJet]
    push_cast
    ring
  have hpoly : (‖r‖ ^ 2 + ‖r‖ ^ 4) * ‖r‖ ^ 2 ≤ 2 * p ^ 6 := by
    have h₄ : ‖r‖ ^ 4 ≤ p ^ 6 :=
      (pow_le_pow_left₀ hr hrp 4).trans (pow_le_pow_right₀ hp (by decide))
    have h₆ : ‖r‖ ^ 6 ≤ p ^ 6 := pow_le_pow_left₀ hr hrp 6
    nlinarith
  have hER : ‖E - E₀ - (δ : ℂ) * E₁‖ ≤
      2 * CE * |δ| ^ 2 * p ^ 6 * G := by
    rw [hE₁id, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
    calc
      _ ≤ CE * (‖r‖ ^ 2 + ‖r‖ ^ 4) * Real.exp (-β * ‖r‖ ^ 2) *
          (|δ| * ‖r‖) ^ 2 := hEtaylor
      _ = CE * |δ| ^ 2 * ((‖r‖ ^ 2 + ‖r‖ ^ 4) * ‖r‖ ^ 2) *
          Real.exp (-β * ‖r‖ ^ 2) := by ring
      _ ≤ CE * |δ| ^ 2 * (2 * p ^ 6) * G := by gcongr
      _ = _ := by ring
  have hid : chartHeatNormalizedDiagonalNumerator A H x v r δ -
      (δ : ℂ) * chartHeatNormalizedDiagonalLinearJet A H x v r -
      (δ : ℂ) ^ 2 * chartHeatNormalizedDiagonalQuadraticJet A H x v r =
      ((U - (δ : ℂ) * U₁ - (δ : ℂ) ^ 2 * U₂) * E +
        (δ : ℂ) * U₁ * (E - E₀ - (δ : ℂ) * E₁)) +
        (δ : ℂ) ^ 2 * U₂ * (E - E₀) := by
    rw [chartHeatNormalizedDiagonalNumerator_eq_amplitude]
    dsimp [U, U₁, U₂, E, E₀, E₁, y, chartHeatNormalizedDiagonalLinearJet,
      chartHeatNormalizedDiagonalQuadraticJet]
    ring
  have hp5 : p ^ 5 ≤ p ^ 10 := pow_le_pow_right₀ hp (by decide)
  have hp7 : p ^ 7 ≤ p ^ 10 := pow_le_pow_right₀ hp (by decide)
  have hp9 : p ^ 9 ≤ p ^ 10 := pow_le_pow_right₀ hp (by decide)
  rw [hid]
  calc
    _ ≤ ‖U - (δ : ℂ) * U₁ - (δ : ℂ) ^ 2 * U₂‖ * ‖E‖ +
        |δ| * ‖U₁‖ * ‖E - E₀ - (δ : ℂ) * E₁‖ +
        |δ| ^ 2 * ‖U₂‖ * ‖E - E₀‖ := by
      have h := (norm_add_le
        ((U - (δ : ℂ) * U₁ - (δ : ℂ) ^ 2 * U₂) * E +
          (δ : ℂ) * U₁ * (E - E₀ - (δ : ℂ) * E₁))
        ((δ : ℂ) ^ 2 * U₂ * (E - E₀))).trans
          (add_le_add (norm_add_le _ _) le_rfl)
      simpa only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs] using h
    _ ≤ (CA * |δ| ^ 3 * p ^ 5) * G +
        |δ| * (2 * M ^ 2 * p ^ 3) * (2 * CE * |δ| ^ 2 * p ^ 6 * G) +
        |δ| ^ 2 * (2 * M ^ 2 * p ^ 4) * (CE * |δ| * p ^ 3 * G) := by gcongr
    _ = (CA * p ^ 5 + 4 * M ^ 2 * CE * p ^ 9 + 2 * M ^ 2 * CE * p ^ 7) *
        |δ| ^ 3 * G := by ring
    _ ≤ (CA * p ^ 10 + 4 * M ^ 2 * CE * p ^ 10 + 2 * M ^ 2 * CE * p ^ 10) *
        |δ| ^ 3 * G := by gcongr
    _ = _ := by ring

end ArithCoh.Archimedean
