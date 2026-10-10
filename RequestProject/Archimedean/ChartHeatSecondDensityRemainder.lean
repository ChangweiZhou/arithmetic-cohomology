module

public import RequestProject.Archimedean.ChartHeatSecondNumeratorRemainder
public import RequestProject.Archimedean.ChartHeatSecondGaussianMajorant

/-! The actual rescaled metric expression has a full-product Gaussian
remainder. Identification with the original differential residual is separate. -/

@[expose] public noncomputable section

open TopologicalSpace Set Metric MeasureTheory
open scoped ContDiff

namespace ArithCoh.Archimedean

def chartHeatSecondRescaledMetricDensity (A H : ℂ → ℝ) (x : ℂ)
    (ε u v w : ℝ) (p q : ℂ) : ℂ :=
  (((Real.pi ^ 3 * H x * u * v * w)⁻¹ : ℝ) : ℂ) *
    chartHeatSecondRescaledNumerator A H x ε u v w p q

def chartHeatSecondFrozenMetricDensity (A H : ℂ → ℝ) (x : ℂ)
    (u v w : ℝ) (p q : ℂ) : ℂ :=
  (((Real.pi ^ 3 * H x * u * v * w)⁻¹ : ℝ) : ℂ) *
    chartHeatSecondFrozenNumerator A H x u v w p q

theorem exists_chartHeatSecondDensityRemainderBound
    {Ω : Opens ℂ} {A H : ℂ → ℝ} (hA : ContDiffOn ℝ ∞ A Ω)
    (hH : ContDiffOn ℝ ∞ H Ω) (hApos : ∀ z ∈ Ω, 0 < A z)
    (hHpos : ∀ z ∈ Ω, 0 < H z) {z₀ : ℂ} {R : ℝ}
    (hKΩ : closedBall z₀ R ⊆ Ω) :
    ∃ c > 0, ∃ C ≥ 0, ∀ x ∈ closedBall z₀ R, ∀ ε : ℝ, 0 < ε →
      ∀ s ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ioo (0 : ℝ) s, ∀ p q : ℂ,
      x + ε • p ∈ closedBall z₀ R → x + ε • q ∈ closedBall z₀ R →
      ‖chartHeatSecondRescaledMetricDensity A H x ε (1-s) (s-r) r p q -
          chartHeatSecondFrozenMetricDensity A H x (1-s) (s-r) r p q‖ ≤
        C * ε * chartHeatSecondGaussianMajorant c ((s,r),(p,q)) := by
  obtain ⟨c, hc, N, hN, hbound⟩ :=
    exists_chartHeatSecondNumeratorRemainderBound hA hH hApos hHpos hKΩ
  obtain ⟨b, hb, Hmax, hbmax, hHb⟩ := exists_positive_chart_weight_bounds
    hH.continuousOn hHpos (isCompact_closedBall z₀ R) hKΩ
  refine ⟨c, hc, N / (Real.pi ^ 3 * b), by positivity, ?_⟩
  intro x hx ε hε s hs r hr p q hp hq
  have hu : 0 < 1-s := sub_pos.mpr hs.2
  have hv : 0 < s-r := sub_pos.mpr hr.2
  have hw : 0 < r := hr.1
  have hHx : 0 < H x := hHpos x (hKΩ hx)
  have hden : 0 < Real.pi ^ 3 * b * (1-s) * (s-r) * r := by positivity
  have hcoeff : (Real.pi ^ 3 * H x * (1-s) * (s-r) * r)⁻¹ ≤
      (Real.pi ^ 3 * b * (1-s) * (s-r) * r)⁻¹ := by
    apply inv_anti₀ hden
    gcongr
    exact (hHb x hx).1
  have h := hbound x hx ε hε (1-s) (s-r) r hu hv hw
    (by linarith [hs.1]) (hr.2.trans hs.2).le p q hp hq
  unfold chartHeatSecondRescaledMetricDensity chartHeatSecondFrozenMetricDensity
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_inv, abs_of_pos (by positivity : 0 < Real.pi ^ 3 * H x * (1-s) * (s-r) * r)]
  calc
    _ ≤ (Real.pi ^ 3 * b * (1-s) * (s-r) * r)⁻¹ *
        (N * ε / (Real.sqrt (s-r) * Real.sqrt r) *
          Real.exp (-c * chartHeatSecondGaussianEnergy (1-s) (s-r) r p q)) :=
      mul_le_mul hcoeff h (norm_nonneg _) (inv_nonneg.mpr hden.le)
    _ = _ := by
      rw [chartHeatSecondGaussianMajorant_formula c hs hr]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring

end ArithCoh.Archimedean
