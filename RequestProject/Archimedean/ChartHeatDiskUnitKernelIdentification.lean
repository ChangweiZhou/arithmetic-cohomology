module

public import RequestProject.Archimedean.ChartHeatSquaredCutoffDensities
public import RequestProject.Archimedean.ChartHeatRetainedUnitDiagonalAsymptotic
public import RequestProject.Archimedean.HeatKernelSecondFubini

/-! Exact identification with the chosen localized Q/unit-residual kernels.
The second term stays right-associated. Its Fubini identity is derived from
the actual compact metric envelopes. The unit residual is not identified
here with the differential residual of the cutoff Q: that has additional
cutoff commutator terms. -/

@[expose] public noncomputable section

open TopologicalSpace Set MeasureTheory
open scoped ContDiff Distributions

namespace ArithCoh.Archimedean

theorem chartHeatDiskFirstCorrection_eq_localized_convolution {Ω : Opens ℂ}
    (A H : ℂ → ℝ) (hApos : ∀ z ∈ Ω, 0 < A z) (hHpos : ∀ z ∈ Ω, 0 < H z)
    (ψ : 𝓓(Ω, ℝ)) {x : ℂ} (hx : x ∈ Ω) (hψx : ψ x = 1) (t : ℝ) :
    chartHeatDiskFirstCorrection A H ψ t x =
      (((A x*H x : ℝ) : ℂ)⁻¹) * measureHeatConvolution (volume : Measure ℂ)
        (chartHeatLocalizedFirstKernel A ψ) (chartHeatLocalizedUnitResidual A H ψ) t x x := by
  unfold chartHeatDiskFirstCorrection chartHeatCutoffFirstDiagonalCorrection
    measureHeatConvolution spatialKernelCompose
  calc
    _ = ∫ s in Ioo (0 : ℝ) t, ∫ z : ℂ, (((A x*H x : ℝ) : ℂ)⁻¹) *
        (chartHeatLocalizedFirstKernel A ψ (t-s) x z * chartHeatLocalizedUnitResidual A H ψ s z x) := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro s hs
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun z => by
        dsimp only
        by_cases hz : ψ z = 0
        · simp only [hz, Complex.ofReal_zero, zero_pow (by decide : 2 ≠ 0), zero_mul,
            chartHeatLocalizedFirstKernel, if_pos (sub_pos.mpr hs.2),
            chartSourceFrozenHeatKernel, hz, mul_zero, zero_mul, Complex.ofReal_zero]
        · have hzΩ : z ∈ Ω := ψ.tsupport_subset (subset_closure hz)
          exact chartHeatFirstDiagonalDensity_squared_localized A H ψ
            (sub_pos.mpr hs.2) hs.1 hψx (hApos x hx).ne' (hHpos x hx).ne'
            (hApos z hzΩ).ne' (hHpos z hzΩ).ne'
    _ = _ := by simp only [integral_const_mul]

theorem chartHeatDiskSecondCorrection_eq_localized_convolution {Ω : Opens ℂ}
    (A H : ℂ → ℝ) (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
    (hApos : ∀ z ∈ Ω, 0 < A z) (hHpos : ∀ z ∈ Ω, 0 < H z)
    (ψ : 𝓓(Ω, ℝ)) (hψ : ∀ z, ‖ψ z‖ ≤ 1)
    {x : ℂ} (hx : x ∈ Ω) (hψx : ψ x = 1) {t : ℝ} (ht1 : t ≤ 1) :
    chartHeatDiskSecondCorrection A H ψ t x =
      (((A x*H x : ℝ) : ℂ)⁻¹) * measureHeatConvolution (volume : Measure ℂ)
        (chartHeatLocalizedFirstKernel A ψ)
        (measureHeatConvolution (volume : Measure ℂ)
          (chartHeatLocalizedUnitResidual A H ψ) (chartHeatLocalizedUnitResidual A H ψ)) t x x := by
  obtain ⟨B,hB,C,hC,hQ,hR⟩ := exists_chartHeatLocalizedUnitEnvelopes A H hA hH hApos hHpos ψ hψ
  rw [measureHeatConvolution_second_eq_nested (volume : Measure ℂ) hQ hR ht1 x x]
  unfold chartHeatDiskSecondCorrection chartHeatCutoffSecondDiagonalCorrection
  calc
    _ = ∫ s in Ioo (0 : ℝ) t, ∫ r in Ioo (0 : ℝ) s, ∫ z : ℂ, ∫ y : ℂ,
        (((A x*H x : ℝ) : ℂ)⁻¹) *
          (chartHeatLocalizedFirstKernel A ψ (t-s) x z *
            (chartHeatLocalizedUnitResidual A H ψ (s-r) z y *
              chartHeatLocalizedUnitResidual A H ψ r y x)) := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro s hs
      apply setIntegral_congr_fun measurableSet_Ioo
      intro r hr
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun z => by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun y => by
          dsimp only
          by_cases hz : ψ z = 0
          · simp only [hz, Complex.ofReal_zero, zero_pow (by decide : 2 ≠ 0), zero_mul,
              chartHeatLocalizedFirstKernel, if_pos (sub_pos.mpr hs.2),
              chartSourceFrozenHeatKernel, hz, mul_zero, zero_mul, Complex.ofReal_zero]
          · have hzΩ : z ∈ Ω := ψ.tsupport_subset (subset_closure hz)
            exact chartHeatSecondDiagonalDensity_squared_localized A H ψ
              (sub_pos.mpr hs.2) (sub_pos.mpr hr.2) hr.1 hψx
              (hApos x hx).ne' (hHpos x hx).ne' (hApos z hzΩ).ne' (hHpos z hzΩ).ne'
    _ = _ := by simp only [integral_const_mul]

theorem chartHeatRetainedUnitDiagonal_eq_localized_convolutions {Ω : Opens ℂ}
    (A H : ℂ → ℝ) (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
    (hApos : ∀ z ∈ Ω, 0 < A z) (hHpos : ∀ z ∈ Ω, 0 < H z)
    (ψ : 𝓓(Ω, ℝ)) (hψ : ∀ z, ‖ψ z‖ ≤ 1)
    {x : ℂ} (hx : x ∈ Ω) (hψx : ψ x = 1) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    chartHeatRetainedUnitDiagonal A H ψ t x =
      (((A x*H x : ℝ) : ℂ)⁻¹) *
        (chartHeatLocalizedFirstKernel A ψ t x x -
          measureHeatConvolution (volume : Measure ℂ)
            (chartHeatLocalizedFirstKernel A ψ) (chartHeatLocalizedUnitResidual A H ψ) t x x +
          measureHeatConvolution (volume : Measure ℂ) (chartHeatLocalizedFirstKernel A ψ)
            (measureHeatConvolution (volume : Measure ℂ)
              (chartHeatLocalizedUnitResidual A H ψ) (chartHeatLocalizedUnitResidual A H ψ)) t x x) := by
  have hQ : chartCutoffFrozenHeatKernel A H (fun _ => 1) t x x =
      (((A x*H x : ℝ) : ℂ)⁻¹) * chartHeatLocalizedFirstKernel A ψ t x x := by
    rw [chartCutoffFrozenHeatKernel_one]
    simp only [chartHeatLocalizedFirstKernel, if_pos ht, chartSourceFrozenHeatKernel,
      hψx, one_mul]
  unfold chartHeatRetainedUnitDiagonal
  rw [hQ, chartHeatDiskFirstCorrection_eq_localized_convolution A H hApos hHpos ψ hx hψx,
    chartHeatDiskSecondCorrection_eq_localized_convolution A H hA hH hApos hHpos ψ hψ hx hψx ht1]
  ring

end ArithCoh.Archimedean
