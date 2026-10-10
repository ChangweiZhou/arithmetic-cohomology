module

public import RequestProject.Archimedean.ChartHeatMetricTaylor
public import RequestProject.Archimedean.ChartHeatPositiveMetricBounds
public import RequestProject.Archimedean.ChartHeatNormalizedExponentialScalarBounds
public import Mathlib.Tactic.GCongr

/-! Uniform exponential remainders produced from the actual smooth positive
area metric. No Taylor remainder or derivative bound is an input. -/

@[expose] public noncomputable section

open TopologicalSpace Set Metric
open scoped ContDiff

namespace ArithCoh.Archimedean

theorem exists_chartHeatExponentialMetricTaylorBound {Ω : Opens ℂ} {A : ℂ → ℝ}
    (hA : ContDiffOn ℝ ∞ A Ω) (hApos : ∀ z ∈ Ω, 0 < A z)
    {z₀ : ℂ} {R : ℝ} (hKΩ : closedBall z₀ R ⊆ Ω) :
    ∃ α > 0, ∃ C ≥ 0, ∀ x ∈ closedBall z₀ R, ∀ y ∈ closedBall z₀ R,
      ∀ v ∈ Icc (0 : ℝ) 1, ∀ r : ℂ,
      |chartHeatNormalizedDiagonalExponential (A x) (A y) v r -
          chartHeatNormalizedDiagonalExponential (A x) (A x) v r| ≤
        C * ‖r‖ ^ 2 * Real.exp (-α * ‖r‖ ^ 2) * ‖y - x‖ ∧
      |chartHeatNormalizedDiagonalExponential (A x) (A y) v r -
          chartHeatNormalizedDiagonalExponential (A x) (A x) v r -
          (-v * fderiv ℝ A x (y - x) * ‖r‖ ^ 2) *
            chartHeatNormalizedDiagonalExponential (A x) (A x) v r| ≤
        C * (‖r‖ ^ 2 + ‖r‖ ^ 4) * Real.exp (-α * ‖r‖ ^ 2) * ‖y - x‖ ^ 2 := by
  obtain ⟨α, hα, Amax, hαmax, hAb⟩ := exists_positive_chart_weight_bounds
    hA.continuousOn hApos (isCompact_closedBall z₀ R) hKΩ
  have hDA : ContinuousOn (fderiv ℝ A) Ω := by
    intro z hz
    exact ((hA.contDiffAt (Ω.isOpen.mem_nhds hz)).fderiv_right
      (m := ∞) (by simp)).continuousAt.continuousWithinAt
  obtain ⟨B, hB⟩ := (isCompact_closedBall z₀ R).bddAbove_image
    (hDA.norm.mono hKΩ)
  let M := max B 0
  have hM : 0 ≤ M := le_max_right _ _
  have hMb (z : ℂ) (hz : z ∈ closedBall z₀ R) : ‖fderiv ℝ A z‖ ≤ M :=
    (hB (Set.mem_image_of_mem _ hz)).trans (le_max_left _ _)
  have hLip (x : ℂ) (hx : x ∈ closedBall z₀ R)
      (y : ℂ) (hy : y ∈ closedBall z₀ R) : |A y - A x| ≤ M * ‖y - x‖ := by
    rw [← Real.norm_eq_abs]
    exact Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (hA.contDiffAt (Ω.isOpen.mem_nhds (hKΩ hz))).differentiableAt (by simp))
      hMb (convex_closedBall z₀ R) hx hy
  obtain ⟨T, hT, hTaylor⟩ := exists_chartHeatFirstOrderTaylorBound hA hKΩ
  let C := M + M ^ 2 + T
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hMC : M ≤ C := by dsimp [C]; nlinarith
  have hTC : M ^ 2 + T ≤ C := by dsimp [C]; linarith
  refine ⟨α, hα, C, hC, ?_⟩
  intro x hx y hy v hv r
  have hax : α ≤ A x := (hAb x hx).1
  have hay : α ≤ A y := (hAb y hy).1
  have hL := hLip x hx y hy
  have hL2 : |A y - A x| ^ 2 ≤ M ^ 2 * ‖y - x‖ ^ 2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ (abs_nonneg _) hL 2
  have hTA : |A y - A x - fderiv ℝ A x (y - x)| ≤ T * ‖y - x‖ ^ 2 := by
    simpa only [Real.norm_eq_abs] using hTaylor x hx y hy
  have hE0 : 0 < chartHeatNormalizedDiagonalExponential (A x) (A x) v r :=
    Real.exp_pos _
  have hEbound := chartHeatNormalizedDiagonalExponential_le hax hax hv r
  let P := -v * ‖r‖ ^ 2 * chartHeatNormalizedDiagonalExponential (A x) (A x) v r
  have hP : |P| ≤ ‖r‖ ^ 2 * Real.exp (-α * ‖r‖ ^ 2) := by
    simp only [P, abs_mul, abs_neg, abs_of_nonneg hv.1, abs_pow,
      abs_of_nonneg (norm_nonneg r), abs_of_pos hE0]
    exact mul_le_mul
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hv.2 (sq_nonneg ‖r‖))
      hEbound hE0.le (sq_nonneg _)
  constructor
  · calc
      _ ≤ ‖r‖ ^ 2 * Real.exp (-α * ‖r‖ ^ 2) * |A y - A x| :=
        chartHeatNormalizedDiagonalExponential_sub_le hax hay hv r
      _ ≤ ‖r‖ ^ 2 * Real.exp (-α * ‖r‖ ^ 2) * (M * ‖y - x‖) :=
        mul_le_mul_of_nonneg_left hL (by positivity)
      _ = M * ‖r‖ ^ 2 * Real.exp (-α * ‖r‖ ^ 2) * ‖y - x‖ := by ring
      _ ≤ _ := by gcongr
  · have hid :
        chartHeatNormalizedDiagonalExponential (A x) (A y) v r -
          chartHeatNormalizedDiagonalExponential (A x) (A x) v r -
          (-v * fderiv ℝ A x (y - x) * ‖r‖ ^ 2) *
            chartHeatNormalizedDiagonalExponential (A x) (A x) v r =
        (chartHeatNormalizedDiagonalExponential (A x) (A y) v r -
          chartHeatNormalizedDiagonalExponential (A x) (A x) v r - P * (A y - A x)) +
          P * (A y - A x - fderiv ℝ A x (y - x)) := by dsimp [P]; ring
    have hscalar := chartHeatNormalizedDiagonalExponential_scalarTaylor_le hax hay hv r
    change |chartHeatNormalizedDiagonalExponential (A x) (A y) v r -
      chartHeatNormalizedDiagonalExponential (A x) (A x) v r - P * (A y - A x)| ≤ _ at hscalar
    have hpoly : M ^ 2 * ‖r‖ ^ 4 + T * ‖r‖ ^ 2 ≤
        (M ^ 2 + T) * (‖r‖ ^ 2 + ‖r‖ ^ 4) := by
      nlinarith [mul_nonneg (sq_nonneg M) (sq_nonneg ‖r‖),
        mul_nonneg hT (pow_nonneg (norm_nonneg r) 4)]
    rw [hid]
    calc
      _ ≤ |chartHeatNormalizedDiagonalExponential (A x) (A y) v r -
            chartHeatNormalizedDiagonalExponential (A x) (A x) v r - P * (A y - A x)| +
          |P| * |A y - A x - fderiv ℝ A x (y - x)| := by
        calc
          _ ≤ |chartHeatNormalizedDiagonalExponential (A x) (A y) v r -
                chartHeatNormalizedDiagonalExponential (A x) (A x) v r - P * (A y - A x)| +
              |P * (A y - A x - fderiv ℝ A x (y - x))| := abs_add_le _ _
          _ = _ := by rw [abs_mul]
      _ ≤ (‖r‖ ^ 4 * Real.exp (-α * ‖r‖ ^ 2)) * (M ^ 2 * ‖y - x‖ ^ 2) +
          (‖r‖ ^ 2 * Real.exp (-α * ‖r‖ ^ 2)) * (T * ‖y - x‖ ^ 2) :=
        add_le_add (hscalar.trans (mul_le_mul_of_nonneg_left hL2 (by positivity)))
          (mul_le_mul hP hTA (abs_nonneg _) (by positivity))
      _ = (M ^ 2 * ‖r‖ ^ 4 + T * ‖r‖ ^ 2) *
          Real.exp (-α * ‖r‖ ^ 2) * ‖y - x‖ ^ 2 := by ring
      _ ≤ ((M ^ 2 + T) * (‖r‖ ^ 2 + ‖r‖ ^ 4)) *
          Real.exp (-α * ‖r‖ ^ 2) * ‖y - x‖ ^ 2 := by gcongr
      _ ≤ _ := by gcongr

end ArithCoh.Archimedean
