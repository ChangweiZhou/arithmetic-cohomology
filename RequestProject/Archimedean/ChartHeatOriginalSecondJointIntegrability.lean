module

public import RequestProject.Archimedean.ChartHeatLocalizedUnitEnvelopes
public import RequestProject.Archimedean.ChartHeatSecondDiagonalDensity
public import RequestProject.Archimedean.HeatKernelSecondTimeProduct

/-! Genuine full joint absolute integrability for the literal original
weighted Q₀*(R₁*R₁) density, before any Fubini or Haar transformation. -/

@[expose] public noncomputable section

open TopologicalSpace Set MeasureTheory
open scoped ContDiff Distributions

namespace ArithCoh.Archimedean

theorem chartHeatSecondDiagonalDensity_localized {Ω : Opens ℂ}
    (A H : ℂ → ℝ) (ψ : 𝓓(Ω, ℝ)) {u v w : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) {x z y : ℂ}
    (hψx : ψ x = 1) (hψz : ψ z = 1) (hψy : ψ y = 1)
    (hAx : A x ≠ 0) (hHx : H x ≠ 0) (hAz : A z ≠ 0) (hHz : H z ≠ 0) :
    chartHeatSecondDiagonalDensity A H u v w x z y =
      (((A x * H x : ℝ) : ℂ)⁻¹) *
        (chartHeatLocalizedFirstKernel A ψ u x z *
          (chartHeatLocalizedUnitResidual A H ψ v z y * chartHeatLocalizedUnitResidual A H ψ w y x)) := by
  unfold chartHeatSecondDiagonalDensity
  rw [chartCutoffFrozenHeatKernel_one]
  simp only [chartHeatLocalizedFirstKernel, chartHeatLocalizedUnitResidual,
    if_pos hu, if_pos hv, if_pos hw, chartSourceFrozenHeatKernel,
    hψx, hψz, hψy, one_mul, Complex.ofReal_one]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hAx, Complex.ofReal_ne_zero.mpr hHx,
    Complex.ofReal_ne_zero.mpr hAz, Complex.ofReal_ne_zero.mpr hHz]
  <;> ring

theorem integrable_chartHeatOriginalSecondDiagonalProduct {Ω : Opens ℂ}
    (A H : ℂ → ℝ) (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
    (hApos : ∀ x ∈ Ω, 0 < A x) (hHpos : ∀ x ∈ Ω, 0 < H x)
    {S : Set ℂ} (hS : IsCompact S) (hsub : S ⊆ Ω)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) {x : ℂ} (hx : x ∈ S)
    {γ : (ℝ × ℝ) × (ℂ × ℂ) → ℂ}
    (hγ : AEStronglyMeasurable γ
      (((volume.restrict (Ioo 0 t)).prod (volume.restrict (Ioo 0 t))).prod
        ((volume : Measure ℂ).prod volume)))
    (hγbound : ∀ s ∈ Ioo 0 t, ∀ r ∈ Ioo 0 t, ∀ z y : ℂ, ‖γ ((s,r),(z,y))‖ ≤ 1)
    (hsupport : ∀ s ∈ Ioo 0 t, ∀ r ∈ Ioo 0 s, ∀ z y : ℂ,
      γ ((s,r),(z,y)) ≠ 0 → z ∈ S ∧ y ∈ S) :
    Integrable (fun q : (ℝ × ℝ) × (ℂ × ℂ) => if q.1.2 < q.1.1 then γ q *
      chartHeatSecondDiagonalDensity A H (t-q.1.1) (q.1.1-q.1.2) q.1.2 x q.2.1 q.2.2 else 0)
      (((volume.restrict (Ioo 0 t)).prod (volume.restrict (Ioo 0 t))).prod
        ((volume : Measure ℂ).prod volume)) := by
  let ψ := chartCompactTargetCutoff Ω S hS hsub
  have hψ (z : ℂ) : ‖ψ z‖ ≤ 1 := chartCompactTargetCutoff_norm_le Ω S hS hsub z
  have hψone (z : ℂ) (hz : z ∈ S) : ψ z = 1 := chartCompactTargetCutoff_eq_one Ω S hS hsub hz
  obtain ⟨B,hB,C,hC,hQ,hR⟩ := exists_chartHeatLocalizedUnitEnvelopes A H hA hH hApos hHpos ψ hψ
  have hi := integrable_measureHeatSecondProduct (volume : Measure ℂ) hQ hR hC ht ht1 x x
  have htimes : ∀ᵐ q : (ℝ × ℝ) × (ℂ × ℂ)
      ∂(((volume.restrict (Ioo 0 t)).prod (volume.restrict (Ioo 0 t))).prod
        ((volume : Measure ℂ).prod volume)), q.1.1 ∈ Ioo 0 t ∧ q.1.2 ∈ Ioo 0 t := by
    have h : ∀ᵐ v : ℝ × ℝ ∂(volume.restrict (Ioo 0 t)).prod (volume.restrict (Ioo 0 t)),
        v.1 ∈ Ioo 0 t ∧ v.2 ∈ Ioo 0 t := by
      rw [Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
    exact Measure.quasiMeasurePreserving_fst.ae h
  have hγae : ∀ᵐ q : (ℝ × ℝ) × (ℂ × ℂ)
      ∂(((volume.restrict (Ioo 0 t)).prod (volume.restrict (Ioo 0 t))).prod
        ((volume : Measure ℂ).prod volume)), ‖γ q‖ ≤ 1 := by
    filter_upwards [htimes] with q hq
    exact hγbound q.1.1 hq.1 q.1.2 hq.2 q.2.1 q.2.2
  have hlocal := (hi.const_mul (((A x * H x : ℝ) : ℂ)⁻¹)).bdd_mul hγ hγae
  apply hlocal.congr
  filter_upwards [htimes] with q hq
  by_cases hrs : q.1.2 < q.1.1
  · simp only [measureHeatSecondProduct, if_pos hrs]
    by_cases hg : γ q = 0
    · simp only [hg,zero_mul]
    · obtain ⟨hz,hy⟩ := hsupport q.1.1 hq.1 q.1.2 ⟨hq.2.1,hrs⟩ q.2.1 q.2.2 hg
      rw [chartHeatSecondDiagonalDensity_localized A H ψ
        (sub_pos.mpr hq.1.2) (sub_pos.mpr hrs) hq.2.1
        (hψone x hx) (hψone q.2.1 hz) (hψone q.2.2 hy)
        (hApos x (hsub hx)).ne' (hHpos x (hsub hx)).ne'
        (hApos q.2.1 (hsub hz)).ne' (hHpos q.2.1 (hsub hz)).ne']
  · simp only [measureHeatSecondProduct, if_neg hrs, mul_zero]

end ArithCoh.Archimedean
