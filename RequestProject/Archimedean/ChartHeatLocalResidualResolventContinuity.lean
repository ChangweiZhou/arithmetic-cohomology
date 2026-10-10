module

public import RequestProject.Archimedean.ChartHeatLocalResidualResolvent
public import RequestProject.Archimedean.HeatKernelResidualContinuity
public import RequestProject.Archimedean.HeatKernelResidualSupport
public import RequestProject.Archimedean.ChartCompactSchurContinuity
public import RequestProject.Archimedean.ChartHeatTimeConvolution

/-! The actual local residual-series operator is strongly continuous on
its positive convergence window and genuinely Bochner integrable at zero.
Fixed compact supports and scalar series continuity supply measurability. -/

@[expose] public noncomputable section

open TopologicalSpace Set Filter MeasureTheory
open scoped ContDiff Distributions Topology

namespace ArithCoh.Archimedean

variable {Ω : Opens ℂ} (A H : ℂ → ℝ)
  (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
  (hApos : ∀ z ∈ Ω, 0 < A z) (hHpos : ∀ z ∈ Ω, 0 < H z)
  (ψ : 𝓓(Ω, ℝ)) (hψ : ∀ z, ‖ψ z‖ ≤ 1)

local notation "E" => chartHeatLocalizedFullResidual A H hA hH hApos hHpos ψ
local notation "Φ" => chartHeatLocalResidualResolvent A H hA hH hApos hHpos ψ hψ
local notation "τ" => chartHeatLocalResidualResolventTime A H hA hH hApos hHpos ψ hψ
local notation "b" => chartHeatLocalResidualEnvelopeConstant A H hA hH hApos hHpos ψ hψ

theorem chartHeatLocalizedFullResidual_source_zero (t : ℝ) (x : ℂ)
    {y : ℂ} (hy : y ∉ tsupport ψ) : E t x y = 0 :=
  chartCompactResidualKernel_source_zero A H hA hH hApos hHpos
    (postcompComplex ψ) (postcompComplex ψ) t x (fun h => hy (postcompComplex_support ψ h))

theorem chartHeatLocalizedFullResidual_target_zero (t : ℝ)
    {x : ℂ} (hx : x ∉ tsupport ψ) (y : ℂ) : E t x y = 0 :=
  chartCompactResidualKernel_target_zero A H hA hH hApos hHpos
    (postcompComplex ψ) (postcompComplex ψ) t (fun h => hx (postcompComplex_support ψ h)) y

theorem chartHeatLocalResidualSeries_source_zero (t : ℝ)
    {y : ℂ} (hy : y ∉ tsupport ψ) (x : ℂ) :
    measureHeatResidualSum volume E t x y = 0 :=
  measureHeatResidualSum_source_zero volume E y
    (fun s z => chartHeatLocalizedFullResidual_source_zero A H hA hH hApos hHpos ψ s z hy) t x

theorem chartHeatLocalResidualSeries_target_zero (t : ℝ)
    {x : ℂ} (hx : x ∉ tsupport ψ) (y : ℂ) :
    measureHeatResidualSum volume E t x y = 0 :=
  measureHeatResidualSum_target_zero volume E x
    (fun s z => chartHeatLocalizedFullResidual_target_zero A H hA hH hApos hHpos ψ s hx z) t y

theorem chartHeatLocalResidualSeries_stripContinuous :
    HeatKernelStripContinuous (measureHeatResidualSum volume E) τ := by
  have he := chartHeatLocalResidual_envelope A H hA hH hApos hHpos ψ hψ
  have ht := chartHeatLocalResidualResolventTime_le_one A H hA hH hApos hHpos ψ hψ
  have he' : MeasureHeatKernelEnvelope (volume : Measure ℂ) E (heatResidualProfile b 0) τ :=
    ⟨he.measurable, fun u hu huτ => he.nonneg u hu (huτ.trans ht),
      fun u hu huτ => he.row_integrable u hu (huτ.trans ht),
      fun u hu huτ => he.column_integrable u hu (huτ.trans ht),
      fun u hu huτ => he.row_mass u hu (huτ.trans ht),
      fun u hu huτ => he.column_mass u hu (huτ.trans ht),
      fun u hu huτ => he.sup_bound u hu (huτ.trans ht)⟩
  have hcont : HeatKernelStripContinuous E τ := by
    intro δ hδ
    apply (continuousOn_chartCompactResidualKernel A H hA hH hApos hHpos
      (postcompComplex ψ) (postcompComplex ψ)).mono
    intro p hp
    exact ⟨hδ.trans_le hp.1, mem_univ _⟩
  have hsource : HeatKernelSourceSupport E τ (tsupport ψ) :=
    fun t _ _ x y hy => chartHeatLocalizedFullResidual_source_zero A H hA hH hApos hHpos ψ t x hy
  exact heatKernelStripContinuous_residualSum volume
    (chartHeatLocalResidualEnvelopeConstant_nonneg A H hA hH hApos hHpos ψ hψ) he'
    ((chartHeatLocalResidualResolventTime_small A H hA hH hApos hHpos ψ hψ
      (t := τ) le_rfl).trans_lt (by norm_num))
    hcont ψ.hasCompactSupport.measurableSet ψ.hasCompactSupport.measure_lt_top.ne hsource

theorem chartHeatLocalResidualResolvent_continuousOn_interval (u : ChartL2)
    {δ : ℝ} (hδ : 0 < δ) :
    ContinuousOn (fun t => Φ t u) (Icc δ τ) := by
  let S (t : Icc δ τ) : L2SchurKernel (volume : Measure ℂ) (volume : Measure ℂ) :=
    chartHeatLocalResidualResolventSchur A H hA hH hApos hHpos ψ hψ t
      (hδ.trans_le t.property.1) t.property.2
  have hc : Continuous (fun t : Icc δ τ => (S t).operator u) := by
    apply continuous_chartCompactSchur_apply S (U := tsupport ψ) (V := tsupport ψ)
    · change Continuous (fun p : (Icc δ τ) × ℂ × ℂ =>
        measureHeatResidualSum volume E p.1 p.2.1 p.2.2)
      exact (chartHeatLocalResidualSeries_stripContinuous A H hA hH hApos hHpos ψ hψ δ hδ).comp_continuous
        (show Continuous (fun p : (Icc δ τ) × ℂ × ℂ =>
          ((p.1 : ℝ), p.2.1, p.2.2)) from by fun_prop)
        (fun p => p.1.property)
    · exact ψ.hasCompactSupport
    · exact ψ.hasCompactSupport
    · exact fun t y hy x => chartHeatLocalResidualSeries_source_zero A H hA hH hApos hHpos ψ t hy x
    · exact fun t x hx y => chartHeatLocalResidualSeries_target_zero A H hA hH hApos hHpos ψ t hx y
  apply continuousOn_iff_continuous_restrict.mpr
  convert hc using 1
  funext t
  change Φ (t : ℝ) u = (S t).operator u
  rw [chartHeatLocalResidualResolvent_eq A H hA hH hApos hHpos ψ hψ
    (hδ.trans_le t.property.1) t.property.2]

theorem chartHeatLocalResidualResolvent_continuousOn (u : ChartL2) :
    ContinuousOn (fun t => Φ t u) (Ioc 0 τ) := by
  intro t ht
  have hc := chartHeatLocalResidualResolvent_continuousOn_interval A H hA hH hApos hHpos ψ hψ u
    (half_pos ht.1) t ⟨(half_lt_self ht.1).le,ht.2⟩
  apply hc.mono_of_mem_nhdsWithin
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (half_lt_self ht.1)),
    self_mem_nhdsWithin] with s hs hsτ
  exact ⟨hs.le,hsτ.2⟩

theorem chartHeatLocalResidualResolvent_aestronglyMeasurable (u : ChartL2)
    (T : ℝ) (hT : T ≤ τ) :
    AEStronglyMeasurable (fun t => Φ t u) (volume.restrict (Ioo 0 T)) :=
  ((chartHeatLocalResidualResolvent_continuousOn A H hA hH hApos hHpos ψ hψ u).mono
    (fun t ht => ⟨ht.1,ht.2.le.trans hT⟩)).aestronglyMeasurable measurableSet_Ioo

theorem chartHeatLocalResidualResolvent_apply_norm_le (u : ChartL2)
    {t : ℝ} (ht : 0 < t) (htτ : t ≤ τ) :
    ‖Φ t u‖ ≤ (2*b*‖u‖)*(Real.sqrt t)⁻¹ := by
  have hn := (Φ t).le_opNorm u
  have hb := chartHeatLocalResidualResolvent_norm_le A H hA hH hApos hHpos ψ hψ ht htτ
  convert hn.trans (mul_le_mul_of_nonneg_right hb (norm_nonneg u)) using 1 <;> ring

theorem chartHeatLocalResidualResolvent_integrableOn (u : ChartL2)
    {T : ℝ} (hTpos : 0 < T) (hT : T ≤ τ) :
    IntegrableOn (fun t => Φ t u) (Ioo 0 T) := by
  apply ((integrableOn_chartHeatTime_inv_sqrt hTpos).const_mul (2*b*‖u‖)).mono'
    (chartHeatLocalResidualResolvent_aestronglyMeasurable A H hA hH hApos hHpos ψ hψ u T hT)
  exact ae_restrict_of_forall_mem measurableSet_Ioo (fun t ht =>
    chartHeatLocalResidualResolvent_apply_norm_le A H hA hH hApos hHpos ψ hψ u ht.1 (ht.2.le.trans hT))

end ArithCoh.Archimedean

