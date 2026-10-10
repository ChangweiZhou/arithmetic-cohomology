module

public import RequestProject.Archimedean.ChartHeatLocalizedUnitEnvelopes
public import RequestProject.Archimedean.ChartHeatFirstDiagonalDensity
public import RequestProject.Archimedean.ChartHeatTimeConvolution

/-! Joint absolute integrability of the literal original (s,z) weighted
first correction. The proof constructs genuine localized kernel envelopes
from smooth compact metric data before using any Haar rescaling identity. -/

@[expose] public noncomputable section

open TopologicalSpace Set MeasureTheory
open scoped ContDiff Distributions

namespace ArithCoh.Archimedean

theorem chartHeatFirstDiagonalDensity_localized {Ω : Opens ℂ}
    (A H : ℂ → ℝ) (ψ : 𝓓(Ω, ℝ)) {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    {x z : ℂ} (hψx : ψ x = 1) (hψz : ψ z = 1)
    (hAx : A x ≠ 0) (hHx : H x ≠ 0) (hAz : A z ≠ 0) (hHz : H z ≠ 0) :
    chartHeatFirstDiagonalDensity A H u v x z =
      (((A x * H x : ℝ) : ℂ)⁻¹) *
        (chartHeatLocalizedFirstKernel A ψ u x z * chartHeatLocalizedUnitResidual A H ψ v z x) := by
  unfold chartHeatFirstDiagonalDensity
  rw [chartCutoffFrozenHeatKernel_one]
  simp only [chartHeatLocalizedFirstKernel, chartHeatLocalizedUnitResidual, if_pos hu, if_pos hv,
    chartSourceFrozenHeatKernel, hψx, hψz, one_mul, Complex.ofReal_one]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hAx, Complex.ofReal_ne_zero.mpr hHx,
    Complex.ofReal_ne_zero.mpr hAz, Complex.ofReal_ne_zero.mpr hHz]
  <;> ring

theorem integrable_chartHeatOriginalFirstDiagonalProduct {Ω : Opens ℂ}
    (A H : ℂ → ℝ) (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
    (hApos : ∀ x ∈ Ω, 0 < A x) (hHpos : ∀ x ∈ Ω, 0 < H x)
    {S : Set ℂ} (hS : IsCompact S) (hsub : S ⊆ Ω)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) {x : ℂ} (hx : x ∈ S)
    {γ : ℝ × ℂ → ℂ}
    (hγ : AEStronglyMeasurable γ ((volume.restrict (Ioo 0 t)).prod volume))
    (hγbound : ∀ s ∈ Ioo 0 t, ∀ z : ℂ, ‖γ (s,z)‖ ≤ 1)
    (hsupport : ∀ s ∈ Ioo 0 t, ∀ z : ℂ, γ (s,z) ≠ 0 → z ∈ S) :
    Integrable (fun q : ℝ × ℂ =>
      γ q * chartHeatFirstDiagonalDensity A H (t-q.1) q.1 x q.2)
      ((volume.restrict (Ioo 0 t)).prod volume) := by
  let ψ := chartCompactTargetCutoff Ω S hS hsub
  have hψ (z : ℂ) : ‖ψ z‖ ≤ 1 := chartCompactTargetCutoff_norm_le Ω S hS hsub z
  have hψone (z : ℂ) (hz : z ∈ S) : ψ z = 1 := chartCompactTargetCutoff_eq_one Ω S hS hsub hz
  obtain ⟨B, hB, C, hC, hQ, hR⟩ :=
    exists_chartHeatLocalizedUnitEnvelopes A H hA hH hApos hHpos ψ hψ
  have hpq : IntegrableOn (fun s : ℝ => B * (C / Real.sqrt s)) (Ioo 0 t) := by
    have hi : Integrable (fun s : ℝ => (Real.sqrt s)⁻¹)
        (volume.restrict (Ioo 0 t)) := integrableOn_chartHeatTime_inv_sqrt ht
    simpa only [IntegrableOn, div_eq_mul_inv, mul_assoc] using hi.const_mul (B * C)
  have hi := integrable_measureHeatConvolution_time_space_product (volume : Measure ℂ)
    hQ hR ht ht1 hpq x x
  have hae : ∀ᵐ q : ℝ × ℂ ∂(volume.restrict (Ioo 0 t)).prod volume,
      q.1 ∈ Ioo 0 t := Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  have hγae : ∀ᵐ q : ℝ × ℂ ∂(volume.restrict (Ioo 0 t)).prod volume, ‖γ q‖ ≤ 1 := by
    filter_upwards [hae] with q hq
    exact hγbound q.1 hq q.2
  have hlocal := (hi.const_mul (((A x * H x : ℝ) : ℂ)⁻¹)).bdd_mul hγ hγae
  apply hlocal.congr
  filter_upwards [hae] with q hq
  by_cases hzero : γ q = 0
  · simp only [hzero, zero_mul]
  · have hz : q.2 ∈ S := hsupport q.1 hq q.2 hzero
    rw [chartHeatFirstDiagonalDensity_localized A H ψ (sub_pos.mpr hq.2) hq.1
      (hψone x hx) (hψone q.2 hz)
      (hApos x (hsub hx)).ne' (hHpos x (hsub hx)).ne'
      (hApos q.2 (hsub hz)).ne' (hHpos q.2 (hsub hz)).ne']

end ArithCoh.Archimedean
