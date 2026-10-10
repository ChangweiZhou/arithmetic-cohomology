module

public import RequestProject.Archimedean.ChartHeatLocalCorrectedInitial
public import RequestProject.Archimedean.ChartHeatLocalResidualResolventContinuity
public import RequestProject.Archimedean.ChartCompactSchurColumns

/-! The literal local full-Volterra kernel has continuous compact columns.
Their actual plane L2 Bochner integral is the existing corrected operator.
These columns can therefore be received through the genuine chart map. -/

@[expose] public noncomputable section

open TopologicalSpace Set Filter MeasureTheory
open scoped ContDiff Distributions Topology

namespace ArithCoh.Archimedean

variable {Ω : Opens ℂ} (A H : ℂ → ℝ)
  (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
  (hApos : ∀ z ∈ Ω, 0 < A z) (hHpos : ∀ z ∈ Ω, 0 < H z)
  (ψ : 𝓓(Ω, ℝ)) (hψ : ∀ z, ‖ψ z‖ ≤ 1)

local notation "Q" => chartHeatLocalizedFirstKernel A ψ
local notation "E" => chartHeatLocalizedFullResidual A H hA hH hApos hHpos ψ
local notation "Klocal" => measureHeatCorrectedKernel volume Q E
local notation "τ" => chartHeatLocalResidualResolventTime A H hA hH hApos hHpos ψ hψ
local notation "b" => chartHeatLocalResidualEnvelopeConstant A H hA hH hApos hHpos ψ hψ
local notation "B₀" => chartHeatLocalHeatEnvelopeConstant A H hA hH hApos hHpos ψ hψ

private theorem localHeat_target_zero (t : ℝ) {x : ℂ} (hx : x ∉ tsupport ψ) (y : ℂ) :
    Q t x y = 0 := by
  simp only [chartHeatLocalizedFirstKernel,
    chartSourceFrozenHeatKernel_target_zero A ψ ψ t hx y,Complex.ofReal_zero,ite_self]

private theorem localHeat_source_zero' (t : ℝ) (x : ℂ) {y : ℂ} (hy : y ∉ tsupport ψ) :
    Q t x y = 0 := by
  simp only [chartHeatLocalizedFirstKernel,
    chartSourceFrozenHeatKernel_source_zero A ψ ψ t x hy,Complex.ofReal_zero,ite_self]

theorem chartHeatLocalCorrectedKernel_target_zero
    (t : ℝ) {x : ℂ} (hx : x ∉ tsupport ψ) (y : ℂ) : Klocal t x y = 0 := by
  have hz : ∀ s z, Q s x z = 0 := fun s z => localHeat_target_zero A ψ s hx z
  simp only [measureHeatCorrectedKernel,measureHeatParametrixTerm,
    measureHeatConvolution,spatialKernelCompose,hz,zero_mul,integral_zero,tsum_zero,sub_self]

theorem chartHeatLocalCorrectedKernel_source_zero
    (t : ℝ) (x : ℂ) {y : ℂ} (hy : y ∉ tsupport ψ) : Klocal t x y = 0 := by
  have hz : ∀ s z, E s z y = 0 :=
    fun s z => chartHeatLocalizedFullResidual_source_zero A H hA hH hApos hHpos ψ s z hy
  have hp : ∀ n s z, measureHeatLeftSignedResidual volume E n s z y = 0 := by
    intro n s z
    simp only [measureHeatLeftSignedResidual,
      measureHeatLeftResidual_source_zero volume E y hz,mul_zero]
  simp only [measureHeatCorrectedKernel,measureHeatParametrixTerm,
    measureHeatConvolution,spatialKernelCompose,hp,mul_zero,integral_zero,tsum_zero,
    localHeat_source_zero' A ψ t x hy,sub_self]

theorem chartHeatLocalCorrectedKernel_stripContinuous :
    HeatKernelStripContinuous Klocal τ := by
  have hτ := chartHeatLocalResidualResolventTime_le_one A H hA hH hApos hHpos ψ hψ
  have hQ := chartHeatLocalHeat_envelope A H hA hH hApos hHpos ψ hψ
  have hE := chartHeatLocalResidual_envelope A H hA hH hApos hHpos ψ hψ
  have hQ' : MeasureHeatKernelEnvelope (volume : Measure ℂ) Q (fun _ => B₀) τ :=
    ⟨hQ.measurable,fun t ht htτ => hQ.nonneg t ht (htτ.trans hτ),
      fun t ht htτ => hQ.row_integrable t ht (htτ.trans hτ),
      fun t ht htτ => hQ.column_integrable t ht (htτ.trans hτ),
      fun t ht htτ => hQ.row_mass t ht (htτ.trans hτ),
      fun t ht htτ => hQ.column_mass t ht (htτ.trans hτ),
      fun t ht htτ => hQ.sup_bound t ht (htτ.trans hτ)⟩
  have hE' : MeasureHeatKernelEnvelope (volume : Measure ℂ) E (heatResidualProfile b 0) τ :=
    ⟨hE.measurable,fun t ht htτ => hE.nonneg t ht (htτ.trans hτ),
      fun t ht htτ => hE.row_integrable t ht (htτ.trans hτ),
      fun t ht htτ => hE.column_integrable t ht (htτ.trans hτ),
      fun t ht htτ => hE.row_mass t ht (htτ.trans hτ),
      fun t ht htτ => hE.column_mass t ht (htτ.trans hτ),
      fun t ht htτ => hE.sup_bound t ht (htτ.trans hτ)⟩
  have hQc : HeatKernelStripContinuous Q τ := by
    intro δ hδ
    have hc := Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_chartSourceFrozenHeatKernel A hA ψ ψ)
    apply (hc.mono (fun p hp => ⟨hδ.trans_le hp.1,mem_univ _⟩)).congr
    intro p hp
    simp only [chartHeatLocalizedFirstKernel,if_pos (hδ.trans_le hp.1),Function.comp_apply]
  have hEc : HeatKernelStripContinuous E τ := by
    intro δ hδ
    apply (continuousOn_chartCompactResidualKernel A H hA hH hApos hHpos
      (postcompComplex ψ) (postcompComplex ψ)).mono
    intro p hp
    exact ⟨hδ.trans_le hp.1,mem_univ _⟩
  exact heatKernelStripContinuous_correctedKernel volume
    (chartHeatLocalHeatEnvelopeConstant_nonneg A H hA hH hApos hHpos ψ hψ)
    (chartHeatLocalResidualEnvelopeConstant_nonneg A H hA hH hApos hHpos ψ hψ)
    hQ' hE'
    ((chartHeatLocalResidualResolventTime_small A H hA hH hApos hHpos ψ hψ
      (t := τ) le_rfl).trans_lt (by norm_num)) hQc hEc
    ψ.hasCompactSupport.measurableSet ψ.hasCompactSupport.measure_lt_top.ne
    (fun t _ _ x y hy => localHeat_source_zero' A ψ t x hy)
    (fun t _ _ x y hy => chartHeatLocalizedFullResidual_source_zero A H hA hH hApos hHpos ψ t x hy)

theorem continuous_chartHeatLocalCorrectedKernel_fixedTime
    {t : ℝ} (ht : 0 < t) (htτ : t ≤ τ) :
    Continuous (fun p : ℂ × ℂ => Klocal t p.1 p.2) :=
  (chartHeatLocalCorrectedKernel_stripContinuous A H hA hH hApos hHpos ψ hψ t ht).comp_continuous
    (show Continuous (fun p : ℂ × ℂ => (t,p.1,p.2)) from by fun_prop)
    (fun _ => ⟨le_rfl,htτ⟩)

theorem chartHeatLocalCorrectedColumn_memLp
    {t : ℝ} (ht : 0 < t) (htτ : t ≤ τ) (y : ℂ) :
    MemLp (fun x => Klocal t x y) 2 (volume : Measure ℂ) := by
  have hc : Continuous (fun x => Klocal t x y) :=
    (continuous_chartHeatLocalCorrectedKernel_fixedTime A H hA hH hApos hHpos ψ hψ ht htτ).comp
      (f := fun x : ℂ => (x,y)) (continuous_id.prodMk continuous_const)
  have hs : tsupport (fun x => Klocal t x y) ⊆ tsupport ψ := by
    apply closure_minimal _ (isClosed_tsupport ψ)
    intro x hx
    by_contra hn
    exact (Function.mem_support.mp hx)
      (chartHeatLocalCorrectedKernel_target_zero A H hA hH hApos hHpos ψ t hn y)
  exact hc.memLp_of_hasCompactSupport
    (ψ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) hs)

def chartHeatLocalCorrectedColumn (t : ℝ) (ht : 0 < t) (htτ : t ≤ τ) (y : ℂ) : ChartL2 :=
  (chartHeatLocalCorrectedColumn_memLp A H hA hH hApos hHpos ψ hψ ht htτ y).toLp
    (fun x => Klocal t x y)

theorem chartHeatLocalCorrectedColumn_ae_eq
    (t : ℝ) (ht : 0 < t) (htτ : t ≤ τ) (y : ℂ) :
    (chartHeatLocalCorrectedColumn A H hA hH hApos hHpos ψ hψ t ht htτ y : ℂ → ℂ) =ᵐ[volume]
      fun x => Klocal t x y :=
  (chartHeatLocalCorrectedColumn_memLp A H hA hH hApos hHpos ψ hψ ht htτ y).coeFn_toLp

theorem chartHeatLocalCorrectedColumn_integrable_and_operator
    {t : ℝ} (ht : 0 < t) (htτ : t ≤ τ) (u : ChartL2) :
    Integrable (fun y : ℂ => u y • chartHeatLocalCorrectedColumn A H hA hH hApos hHpos ψ hψ t ht htτ y) ∧
    chartHeatLocalCorrectedOperator A H hA hH hApos hHpos ψ hψ t u =
      ∫ y : ℂ, u y • chartHeatLocalCorrectedColumn A H hA hH hApos hHpos ψ hψ t ht htτ y := by
  have hc := continuous_chartHeatLocalCorrectedKernel_fixedTime A H hA hH hApos hHpos ψ hψ ht htτ
  have htarget : ∀ x y : ℂ, x ∉ tsupport ψ → Klocal t x y = 0 :=
    fun x y hx => chartHeatLocalCorrectedKernel_target_zero A H hA hH hApos hHpos ψ t hx y
  have hsource : ∀ x y : ℂ, y ∉ tsupport ψ → Klocal t x y = 0 :=
    fun x y hy => chartHeatLocalCorrectedKernel_source_zero A H hA hH hApos hHpos ψ t x hy
  obtain ⟨B,hB,hbound⟩ := exists_bound_compact_kernel (Klocal t) (tsupport ψ) (tsupport ψ)
    ψ.hasCompactSupport ψ.hasCompactSupport hc htarget hsource
  refine ⟨integrable_planeL2_compact_columns (Klocal t)
    (chartHeatLocalCorrectedColumn A H hA hH hApos hHpos ψ hψ t ht htτ)
    (tsupport ψ) (tsupport ψ) ψ.hasCompactSupport ψ.hasCompactSupport
    (chartHeatLocalCorrectedColumn_ae_eq A H hA hH hApos hHpos ψ hψ t ht htτ)
    htarget hsource hc hB hbound u,?_⟩
  rw [chartHeatLocalCorrectedOperator_eq_schur A H hA hH hApos hHpos ψ hψ ht htτ]
  have hk : (chartHeatLocalCorrectedSchur A H hA hH hApos hHpos ψ hψ t ht htτ).kernel = Klocal t := by
    funext x y
    exact chartHeatLocalCorrectedSchur_kernel A H hA hH hApos hHpos ψ hψ t ht htτ x y
  exact compactSchur_operator_eq_integral_columns
    (chartHeatLocalCorrectedSchur A H hA hH hApos hHpos ψ hψ t ht htτ)
    (chartHeatLocalCorrectedColumn A H hA hH hApos hHpos ψ hψ t ht htτ)
    (tsupport ψ) (tsupport ψ) ψ.hasCompactSupport ψ.hasCompactSupport
    (by simpa only [hk] using chartHeatLocalCorrectedColumn_ae_eq A H hA hH hApos hHpos ψ hψ t ht htτ)
    (by simpa only [hk] using htarget)
    (by simpa only [hk] using hsource)
    (by simpa only [hk] using hc) hB (by simpa only [hk] using hbound) u

end ArithCoh.Archimedean
