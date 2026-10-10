module

public import RequestProject.Archimedean.ChartHeatSecondFrozenDensityIdentity

/-! Uniform full-product domination of the genuine frozen metric coefficient.
Its entire plane tail is controlled independently of the variable-metric cutoff. -/

@[expose] public noncomputable section

open TopologicalSpace Set Metric MeasureTheory
open scoped ContDiff

namespace ArithCoh.Archimedean

theorem exists_chartHeatSecondFrozenDensityMajorant
    {Ω : Opens ℂ} {A H : ℂ → ℝ} (hA : ContDiffOn ℝ ∞ A Ω)
    (hH : ContDiffOn ℝ ∞ H Ω) (hApos : ∀ z ∈ Ω, 0 < A z)
    (hHpos : ∀ z ∈ Ω, 0 < H z) {z₀ : ℂ} {R : ℝ}
    (hKΩ : closedBall z₀ R ⊆ Ω) :
    ∃ c > 0, ∃ D ≥ 0, ∀ x ∈ closedBall z₀ R,
      ∀ s ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ioo (0 : ℝ) s, ∀ p q : ℂ,
      ‖chartHeatSecondFrozenMetricDensity A H x (1-s) (s-r) r p q‖ ≤
        D * chartHeatSecondGaussianMajorant c ((s,r),(p,q)) := by
  obtain ⟨c, hc, B, hB, C, hC, hb⟩ :=
    exists_chartHeatSecondFrozenJetGaussianBounds hA hH hApos hHpos hKΩ
  obtain ⟨a, ha, Amax, haAmax, hAb⟩ := exists_positive_chart_weight_bounds
    hA.continuousOn hApos (isCompact_closedBall z₀ R) hKΩ
  obtain ⟨b, hbpos, Hmax, hbHmax, hHb⟩ := exists_positive_chart_weight_bounds
    hH.continuousOn hHpos (isCompact_closedBall z₀ R) hKΩ
  let D := (Amax * Hmax) ^ 2 * B * C ^ 2
  have hAmax : 0 ≤ Amax := (ha.trans_le haAmax).le
  have hHmax : 0 ≤ Hmax := (hbpos.trans_le hbHmax).le
  refine ⟨c, hc, D, by dsimp [D]; positivity, ?_⟩
  intro x hx s hs r hr p q
  have hAx : 0 < A x := hApos x (hKΩ hx)
  have hHx : 0 < H x := hHpos x (hKΩ hx)
  have hu : 0 < 1-s := sub_pos.mpr hs.2
  have hv : 0 < s-r := sub_pos.mpr hr.2
  have hw : 0 < r := hr.1
  have hweight : (A x * H x) ^ 2 ≤ (Amax * Hmax) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hAx.le hHx.le)
      (mul_le_mul (hAb x hx).2 (hHb x hx).2 hHx.le hAmax) 2
  have hQ := (hb x hx (1-s) hu 0 p).1
  have hJ := (hb x hx (s-r) hv p q).2
  have hL := (hb x hx r hw q 0).2
  simp only [zero_sub, norm_neg, sub_zero] at hQ hL
  have he : Real.exp (-c * ‖p‖ ^ 2 / (1-s)) *
      Real.exp (-c * ‖p-q‖ ^ 2 / (s-r)) * Real.exp (-c * ‖q‖ ^ 2 / r) =
      Real.exp (-c * chartHeatSecondGaussianEnergy (1-s) (s-r) r p q) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    unfold chartHeatSecondGaussianEnergy
    ring
  rw [← chartHeatSecondFrozenProduct_density A H x hAx.ne' hHx.ne' hu.ne' hv.ne' hw.ne']
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg (A x * H x))]
  calc
    _ ≤ (Amax * Hmax) ^ 2 *
        ((B / (1-s) * Real.exp (-c * ‖p‖ ^ 2 / (1-s))) *
          ((C / ((s-r) * Real.sqrt (s-r)) * Real.exp (-c * ‖p-q‖ ^ 2 / (s-r))) *
            (C / (r * Real.sqrt r) * Real.exp (-c * ‖q‖ ^ 2 / r)))) := by gcongr
    _ = D * (Real.exp (-c * ‖p‖ ^ 2 / (1-s)) *
        Real.exp (-c * ‖p-q‖ ^ 2 / (s-r)) * Real.exp (-c * ‖q‖ ^ 2 / r)) /
        ((1-s) * (s-r) * r * Real.sqrt (s-r) * Real.sqrt r) := by
      dsimp only [D]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ = _ := by rw [he, chartHeatSecondGaussianMajorant_formula c hs hr]; ring

theorem chartHeatSecondFrozenMetricProduct_integrable
    {Ω : Opens ℂ} {A H : ℂ → ℝ} (hA : ContDiffOn ℝ ∞ A Ω)
    (hH : ContDiffOn ℝ ∞ H Ω) (hApos : ∀ z ∈ Ω, 0 < A z)
    (hHpos : ∀ z ∈ Ω, 0 < H z) {z₀ : ℂ} {R : ℝ}
    (hKΩ : closedBall z₀ R ⊆ Ω) (x : ℂ) (hx : x ∈ closedBall z₀ R) :
    Integrable (chartHeatSecondFrozenMetricProduct A H x) chartHeatSecondUnitProductMeasure ∧
      (∫ z, chartHeatSecondFrozenMetricProduct A H x z ∂chartHeatSecondUnitProductMeasure) =
        chartHeatSecondDiagonalConstantNormalized A H x := by
  obtain ⟨hi, heq⟩ := chartHeatSecondDiagonalMetricIntegral_integrable
    hA hH hApos hHpos hKΩ x hx
  have hae := chartHeatSecondFrozenMetricProduct_ae_jet A H x
    (hApos x (hKΩ hx)).ne' (hHpos x (hKΩ hx)).ne'
  exact ⟨hi.congr hae.symm, (integral_congr_ae hae).trans heq.symm⟩

end ArithCoh.Archimedean
