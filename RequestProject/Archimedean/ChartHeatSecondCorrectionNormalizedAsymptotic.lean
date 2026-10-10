module

public import RequestProject.Archimedean.ChartHeatSecondCutoffDefect
public import RequestProject.Archimedean.ChartHeatSecondIntegralError

/-! The actual normalized retained second correction has its genuine metric
coefficient plus a uniform O(epsilon) remainder. Joint absolute integrability,
the metric comparison, and the nonradial cutoff defect are all conclusions. -/

@[expose] public noncomputable section

open TopologicalSpace Set Metric MeasureTheory
open scoped ContDiff

namespace ArithCoh.Archimedean

def chartHeatSecondRescaledCutoffProduct (A H : ℂ → ℝ) (x : ℂ) (ε : ℝ)
    (γ : (ℝ × ℝ) × (ℂ × ℂ) → ℂ) (z : (ℝ × ℝ) × (ℂ × ℂ)) : ℂ :=
  if z.1.2 < z.1.1 then γ z *
    chartHeatSecondRescaledMetricDensity A H x ε (1-z.1.1) (z.1.1-z.1.2) z.1.2 z.2.1 z.2.2
  else 0

theorem chartHeatSecondRescaledCutoffProduct_split (A H : ℂ → ℝ) (x : ℂ) (ε : ℝ)
    (γ : (ℝ × ℝ) × (ℂ × ℂ) → ℂ) (z : (ℝ × ℝ) × (ℂ × ℂ)) :
    chartHeatSecondRescaledCutoffProduct A H x ε γ z =
      chartHeatSecondCutoffError A H x ε γ z +
      chartHeatSecondFrozenCutoffDefect A H x γ z +
      chartHeatSecondFrozenMetricProduct A H x z := by
  by_cases h : z.1.2 < z.1.1
  · simp only [chartHeatSecondRescaledCutoffProduct, chartHeatSecondCutoffError,
      chartHeatSecondFrozenCutoffDefect, chartHeatSecondFrozenMetricProduct, if_pos h]
    ring
  · simp only [chartHeatSecondRescaledCutoffProduct, chartHeatSecondCutoffError,
      chartHeatSecondFrozenCutoffDefect, chartHeatSecondFrozenMetricProduct,
      if_neg h, mul_zero, add_zero]

theorem exists_chartHeatSecondCorrectionNormalizedAsymptotic
    {Ω : Opens ℂ} {A H : ℂ → ℝ} (hA : ContDiffOn ℝ ∞ A Ω)
    (hH : ContDiffOn ℝ ∞ H Ω) (hApos : ∀ z ∈ Ω, 0 < A z)
    (hHpos : ∀ z ∈ Ω, 0 < H z) {z₀ : ℂ} {R d : ℝ}
    (hKΩ : closedBall z₀ R ⊆ Ω) (hd : 0 < d) :
    ∃ C ≥ 0, ∀ x ∈ closedBall z₀ R, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ γ : (ℝ × ℝ) × (ℂ × ℂ) → ℂ,
      AEStronglyMeasurable γ chartHeatSecondUnitProductMeasure →
      (∀ s ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ioo (0 : ℝ) s, ∀ p q : ℂ,
        ‖γ ((s,r),(p,q))‖ ≤ 1) →
      (∀ s ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ioo (0 : ℝ) s, ∀ p q : ℂ,
        γ ((s,r),(p,q)) ≠ 0 →
          x+ε • p ∈ closedBall z₀ R ∧ x+ε • q ∈ closedBall z₀ R) →
      (∀ s ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ioo (0 : ℝ) s, ∀ p q : ℂ,
        γ ((s,r),(p,q)) ≠ 1 → d ≤ ε*‖p‖ ∨ d ≤ ε*‖q‖) →
      Integrable (chartHeatSecondRescaledCutoffProduct A H x ε γ) chartHeatSecondUnitProductMeasure ∧
      ‖(∫ z, chartHeatSecondRescaledCutoffProduct A H x ε γ z ∂chartHeatSecondUnitProductMeasure) -
        chartHeatSecondDiagonalConstantNormalized A H x‖ ≤ C*ε := by
  obtain ⟨CE,hCE,herror⟩ := exists_chartHeatSecondIntegralErrorBound hA hH hApos hHpos hKΩ
  obtain ⟨CD,hCD,hdefect⟩ := exists_chartHeatSecondFrozenCutoffDefectBound
    hA hH hApos hHpos hKΩ hd
  refine ⟨CE+CD, add_nonneg hCE hCD, ?_⟩
  intro x hx ε hε hε1 γ hγ hγbound hsupport hoff
  obtain ⟨hiE,hE⟩ := herror x hx ε hε γ hγ hγbound hsupport
  obtain ⟨hiD,hD⟩ := hdefect x hx ε hε hε1 γ hγ hγbound hoff
  obtain ⟨hiF,hF⟩ := chartHeatSecondFrozenMetricProduct_integrable hA hH hApos hHpos hKΩ x hx
  let E := chartHeatSecondCutoffError A H x ε γ
  let D := chartHeatSecondFrozenCutoffDefect A H x γ
  let F := chartHeatSecondFrozenMetricProduct A H x
  have hiED : Integrable (fun z => E z + D z) chartHeatSecondUnitProductMeasure := hiE.add hiD
  have hi : Integrable (chartHeatSecondRescaledCutoffProduct A H x ε γ)
      chartHeatSecondUnitProductMeasure :=
    (hiED.add hiF).congr (Filter.Eventually.of_forall fun z =>
      (chartHeatSecondRescaledCutoffProduct_split A H x ε γ z).symm)
  have hint : (∫ z, chartHeatSecondRescaledCutoffProduct A H x ε γ z
      ∂chartHeatSecondUnitProductMeasure) =
      (∫ z, E z ∂chartHeatSecondUnitProductMeasure) +
      (∫ z, D z ∂chartHeatSecondUnitProductMeasure) +
      (∫ z, F z ∂chartHeatSecondUnitProductMeasure) := by
    calc
      _ = ∫ z, E z + D z + F z ∂chartHeatSecondUnitProductMeasure :=
        integral_congr_ae (Filter.Eventually.of_forall fun z =>
          chartHeatSecondRescaledCutoffProduct_split A H x ε γ z)
      _ = (∫ z, E z + D z ∂chartHeatSecondUnitProductMeasure) +
          ∫ z, F z ∂chartHeatSecondUnitProductMeasure := integral_add hiED hiF
      _ = _ := congrArg (fun z : ℂ => z + ∫ z, F z ∂chartHeatSecondUnitProductMeasure)
        (integral_add hiE hiD)
  refine ⟨hi, ?_⟩
  rw [hint, hF, add_sub_cancel_right]
  exact (norm_add_le _ _).trans ((add_le_add hE hD).trans_eq (by ring))

end ArithCoh.Archimedean
