module

public import RequestProject.Archimedean.ChartHeatSecondCorrectionNormalizedAsymptotic

/-! Genuine Fubini conversion for the normalized cutoff second correction.
The required absolute integrability is the conclusion of the actual metric
remainder and cutoff producers at its use site. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace ArithCoh.Archimedean

theorem chartHeatSecondRescaledCutoffProduct_integral_eq_nested
    (A H : ℂ → ℝ) (x : ℂ) (ε : ℝ) (γ : (ℝ × ℝ) × (ℂ × ℂ) → ℂ)
    (hi : Integrable (chartHeatSecondRescaledCutoffProduct A H x ε γ)
      chartHeatSecondUnitProductMeasure) :
    (∫ z, chartHeatSecondRescaledCutoffProduct A H x ε γ z ∂chartHeatSecondUnitProductMeasure) =
      ∫ s in Ioo (0 : ℝ) 1, ∫ r in Ioo (0 : ℝ) s, ∫ p : ℂ, ∫ q : ℂ,
        γ ((s,r),(p,q))*chartHeatSecondRescaledMetricDensity A H x ε (1-s) (s-r) r p q := by
  let F := chartHeatSecondRescaledCutoffProduct A H x ε γ
  have hi' : Integrable F
      (((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))).prod
        ((volume : Measure ℂ).prod volume)) := hi
  have hslice := Measure.ae_ae_of_ae_prod hi'.prod_right_ae
  change (∫ z, F z ∂(((volume.restrict (Ioo (0 : ℝ) 1)).prod
    (volume.restrict (Ioo (0 : ℝ) 1))).prod ((volume : Measure ℂ).prod volume))) = _
  rw [integral_prod _ hi', integral_prod _ hi'.integral_prod_left]
  apply integral_congr_ae
  filter_upwards [hslice, ae_restrict_mem measurableSet_Ioo] with s hs hsT
  calc
    _ = ∫ r in Ioo (0 : ℝ) 1, if r < s then
        (∫ p : ℂ, ∫ q : ℂ,
          γ ((s,r),(p,q))*chartHeatSecondRescaledMetricDensity A H x ε (1-s) (s-r) r p q)
        else 0 := by
      apply integral_congr_ae
      filter_upwards [hs] with r hr
      by_cases hrs : r < s
      · simp only [F, chartHeatSecondRescaledCutoffProduct, if_pos hrs] at hr ⊢
        exact integral_prod _ hr
      · simp only [F, chartHeatSecondRescaledCutoffProduct, if_neg hrs, integral_zero]
    _ = _ := heatTimeTriangle_row_eq
      (fun s r => ∫ p : ℂ, ∫ q : ℂ,
        γ ((s,r),(p,q))*chartHeatSecondRescaledMetricDensity A H x ε (1-s) (s-r) r p q) 1 s hsT

end ArithCoh.Archimedean
