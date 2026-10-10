module

public import RequestProject.Archimedean.ChartHeatSecondGaussianTail
public import RequestProject.Archimedean.ChartHeatSecondFrozenDensityBounds
public import RequestProject.Archimedean.ChartHeatSecondCutoffMeasurability

/-! A genuine cutoff defect bound for the second diagonal coefficient.
The cutoff may be nonradial and depend on all four time/space variables.
The uniform constant is produced from actual compact metric jets. -/

@[expose] public noncomputable section

open TopologicalSpace Set Metric MeasureTheory
open scoped ContDiff

namespace ArithCoh.Archimedean

def chartHeatSecondFrozenCutoffDefect (A H : ℂ → ℝ) (x : ℂ)
    (γ : (ℝ × ℝ) × (ℂ × ℂ) → ℂ) (z : (ℝ × ℝ) × (ℂ × ℂ)) : ℂ :=
  (γ z - 1) * chartHeatSecondFrozenMetricProduct A H x z

theorem exists_chartHeatSecondFrozenCutoffDefectBound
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
        γ ((s,r),(p,q)) ≠ 1 → d ≤ ε*‖p‖ ∨ d ≤ ε*‖q‖) →
      Integrable (chartHeatSecondFrozenCutoffDefect A H x γ) chartHeatSecondUnitProductMeasure ∧
      ‖∫ z, chartHeatSecondFrozenCutoffDefect A H x γ z ∂chartHeatSecondUnitProductMeasure‖ ≤ C*ε := by
  obtain ⟨c,hc,D,hD,hbound⟩ := exists_chartHeatSecondFrozenDensityMajorant
    hA hH hApos hHpos hKΩ
  let K := 4*D/(c*d^2)
  let M := ∫ z, chartHeatSecondGaussianMajorant (c/2) z ∂chartHeatSecondUnitProductMeasure
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hM : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
  refine ⟨K*M, mul_nonneg hK hM, ?_⟩
  intro x hx ε hε hε1 γ hγ hγbound hoff
  have hF : Measurable (chartHeatSecondFrozenMetricProduct A H x) :=
    Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop))
      (measurable_chartHeatSecondFrozenMetricDensity A H x) measurable_const
  have hm : AEStronglyMeasurable (chartHeatSecondFrozenCutoffDefect A H x γ)
      chartHeatSecondUnitProductMeasure := (hγ.sub aestronglyMeasurable_const).mul hF.aestronglyMeasurable
  have hi := (integrable_chartHeatSecondGaussianMajorant (half_pos hc)).const_mul (K*ε)
  have hb : ∀ᵐ z : (ℝ × ℝ) × (ℂ × ℂ) ∂chartHeatSecondUnitProductMeasure,
      ‖chartHeatSecondFrozenCutoffDefect A H x γ z‖ ≤
        (K*ε)*chartHeatSecondGaussianMajorant (c/2) z := by
    filter_upwards [chartHeatSecondUnitProductMeasure_ae_times] with z hz
    rcases z with ⟨⟨s,r⟩,⟨p,q⟩⟩
    by_cases hrs : r < s
    · have hr : r ∈ Ioo (0 : ℝ) s := ⟨hz.2.1,hrs⟩
      by_cases hg : γ ((s,r),(p,q)) = 1
      · simp only [chartHeatSecondFrozenCutoffDefect, hg, sub_self, zero_mul, norm_zero]
        exact mul_nonneg (mul_nonneg hK hε.le) (norm_nonneg _)
      · have htwo : ‖γ ((s,r),(p,q))-1‖ ≤ 2 := by
          calc
            _ ≤ ‖γ ((s,r),(p,q))‖ + 1 := by
              simpa only [norm_one] using norm_sub_le (γ ((s,r),(p,q))) (1 : ℂ)
            _ ≤ 2 := by linarith [hγbound s hz.1 r hr p q]
        have htail := chartHeatSecondGaussianMajorant_tail hc hd hε hz.1 hr p q
          (hoff s hz.1 r hr p q hg)
        have hfactor := chartHeatSecondGaussianTail_factor_le hc hd hε hε1
        simp only [chartHeatSecondFrozenCutoffDefect, chartHeatSecondFrozenMetricProduct,
          if_pos hrs, norm_mul]
        calc
          _ ≤ 2*(D*chartHeatSecondGaussianMajorant c ((s,r),(p,q))) :=
            mul_le_mul htwo (hbound x hx s hz.1 r hr p q) (norm_nonneg _) (by norm_num)
          _ ≤ 2*(D*(Real.exp (-(c/2)*(d/ε)^2)*
              chartHeatSecondGaussianMajorant (c/2) ((s,r),(p,q)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htail hD) (by norm_num)
          _ ≤ 2*(D*((2/(c*d^2)*ε)*
              chartHeatSecondGaussianMajorant (c/2) ((s,r),(p,q)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hfactor (norm_nonneg _)) hD) (by norm_num)
          _ = _ := by dsimp [K]; ring
    · simp only [chartHeatSecondFrozenCutoffDefect, chartHeatSecondFrozenMetricProduct,
        if_neg hrs, mul_zero, norm_zero]
      exact mul_nonneg (mul_nonneg hK hε.le) (norm_nonneg _)
  have herr := hi.mono' hm hb
  refine ⟨herr, ?_⟩
  calc
    _ ≤ ∫ z, ‖chartHeatSecondFrozenCutoffDefect A H x γ z‖ ∂chartHeatSecondUnitProductMeasure :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ z, (K*ε)*chartHeatSecondGaussianMajorant (c/2) z ∂chartHeatSecondUnitProductMeasure :=
      integral_mono_ae herr.norm hi hb
    _ = (K*ε)*M := integral_const_mul _ _
    _ = _ := by ring

end ArithCoh.Archimedean
