module

public import RequestProject.Archimedean.ChartHeatLocalVolterraDefectOperator
public import RequestProject.Archimedean.ChartCompactSchurColumns
public import RequestProject.Archimedean.ChartHeatLocalDefectColumns
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.Base
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.Base
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ChartHeatLocalResidualResolvent
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ChartHeatLocalResidualResolventContinuity
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ChartHeatLocalVolterraDefectOperator

/-! Actual continuous compact columns of the local residual series and
its multiplier defect. Their Bochner integrals are the existing operators;
these are the columns transported into the original finite chart array. -/

@[expose] public noncomputable section

open TopologicalSpace Set Filter MeasureTheory
open scoped ContDiff Distributions Topology

namespace ArithCoh.Archimedean.AtlasPort.UHG.L
variable {Ω : Opens ℂ} (A H : ℂ → ℝ)
  (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
  (hApos : ∀ z ∈ Ω, 0 < A z) (hHpos : ∀ z ∈ Ω, 0 < H z)
  (ψ : 𝓓(Ω, ℝ)) (hψ : ∀ z, ‖ψ z‖ ≤ 1)
  (LD : LocalEnvelopeData A H hA hH hApos hHpos ψ hψ)

local notation "E" => chartHeatLocalizedFullResidual A H hA hH hApos hHpos ψ
local notation "Phi" => measureHeatResidualSum volume E
local notation "Φ" => chartHeatLocalResidualResolvent A H hA hH hApos hHpos ψ hψ LD
local notation "τ" => chartHeatLocalResidualResolventTime A H hA hH hApos hHpos ψ hψ LD
local notation "M" => chartCutoffL2Multiplier ψ ψ hψ hψ
local notation "F" => chartHeatLocalVolterraMultiplierDefect A H hA hH hApos hHpos ψ

theorem continuous_chartHeatLocalResidualSeries_fixedTime
    {t : ℝ} (ht : 0 < t) (htτ : t ≤ τ) :
    Continuous (fun p : ℂ × ℂ => Phi t p.1 p.2) :=
  (chartHeatLocalResidualSeries_stripContinuous A H hA hH hApos hHpos ψ hψ LD t ht).comp_continuous
    (show Continuous (fun p : ℂ × ℂ => (t,p.1,p.2)) from by fun_prop)
    (fun _ => ⟨le_rfl,htτ⟩)

theorem chartHeatLocalResidualSeriesColumn_memLp
    {t : ℝ} (ht : 0 < t) (htτ : t ≤ τ) (y : ℂ) :
    MemLp (fun x => Phi t x y) 2 (volume : Measure ℂ) := by
  have hc : Continuous (fun x => Phi t x y) :=
    (continuous_chartHeatLocalResidualSeries_fixedTime A H hA hH hApos hHpos ψ hψ LD ht htτ).comp
      (continuous_id.prodMk continuous_const)
  have hs : tsupport (fun x => Phi t x y) ⊆ tsupport ψ := by
    apply closure_minimal _ (isClosed_tsupport ψ)
    intro x hx
    by_contra hn
    exact (Function.mem_support.mp hx)
      (chartHeatLocalResidualSeries_target_zero A H hA hH hApos hHpos ψ t hn y)
  exact hc.memLp_of_hasCompactSupport
    (ψ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) hs)

def chartHeatLocalResidualSeriesColumn (t : ℝ) (ht : 0 < t) (htτ : t ≤ τ) (y : ℂ) : ChartL2 :=
  (chartHeatLocalResidualSeriesColumn_memLp A H hA hH hApos hHpos ψ hψ LD ht htτ y).toLp
    (fun x => Phi t x y)

theorem chartHeatLocalResidualSeriesColumn_ae_eq
    (t : ℝ) (ht : 0 < t) (htτ : t ≤ τ) (y : ℂ) :
    (chartHeatLocalResidualSeriesColumn A H hA hH hApos hHpos ψ hψ LD t ht htτ y : ℂ → ℂ) =ᵐ[volume]
      fun x => Phi t x y :=
  (chartHeatLocalResidualSeriesColumn_memLp A H hA hH hApos hHpos ψ hψ LD ht htτ y).coeFn_toLp

theorem chartHeatLocalResidualSeriesColumn_integrable
    {t : ℝ} (ht : 0 < t) (htτ : t ≤ τ) (u : ChartL2) :
    Integrable (fun y : ℂ => u y • chartHeatLocalResidualSeriesColumn A H hA hH hApos hHpos ψ hψ LD t ht htτ y) := by
  have hc := continuous_chartHeatLocalResidualSeries_fixedTime A H hA hH hApos hHpos ψ hψ LD ht htτ
  have htarget : ∀ x y : ℂ, x ∉ tsupport ψ → Phi t x y = 0 :=
    fun x y hx => chartHeatLocalResidualSeries_target_zero A H hA hH hApos hHpos ψ t hx y
  have hsource : ∀ x y : ℂ, y ∉ tsupport ψ → Phi t x y = 0 :=
    fun x y hy => chartHeatLocalResidualSeries_source_zero A H hA hH hApos hHpos ψ t hy x
  obtain ⟨B,hB,hbound⟩ := exists_bound_compact_kernel (Phi t) (tsupport ψ) (tsupport ψ)
    ψ.hasCompactSupport ψ.hasCompactSupport hc htarget hsource
  exact integrable_planeL2_compact_columns (Phi t)
    (chartHeatLocalResidualSeriesColumn A H hA hH hApos hHpos ψ hψ LD t ht htτ)
    (tsupport ψ) (tsupport ψ) ψ.hasCompactSupport ψ.hasCompactSupport
    (chartHeatLocalResidualSeriesColumn_ae_eq A H hA hH hApos hHpos ψ hψ LD t ht htτ)
    htarget hsource hc hB hbound u

theorem chartHeatLocalResidualResolvent_eq_integral_columns
    {t : ℝ} (ht : 0 < t) (htτ : t ≤ τ) (u : ChartL2) :
    Φ t u = ∫ y : ℂ, u y • chartHeatLocalResidualSeriesColumn A H hA hH hApos hHpos ψ hψ LD t ht htτ y := by
  have hc := continuous_chartHeatLocalResidualSeries_fixedTime A H hA hH hApos hHpos ψ hψ LD ht htτ
  have htarget : ∀ x y : ℂ, x ∉ tsupport ψ → Phi t x y = 0 :=
    fun x y hx => chartHeatLocalResidualSeries_target_zero A H hA hH hApos hHpos ψ t hx y
  have hsource : ∀ x y : ℂ, y ∉ tsupport ψ → Phi t x y = 0 :=
    fun x y hy => chartHeatLocalResidualSeries_source_zero A H hA hH hApos hHpos ψ t hy x
  obtain ⟨B,hB,hbound⟩ := exists_bound_compact_kernel (Phi t) (tsupport ψ) (tsupport ψ)
    ψ.hasCompactSupport ψ.hasCompactSupport hc htarget hsource
  rw [chartHeatLocalResidualResolvent_eq A H hA hH hApos hHpos ψ hψ LD ht htτ]
  exact compactSchur_operator_eq_integral_columns
    (chartHeatLocalResidualResolventSchur A H hA hH hApos hHpos ψ hψ LD t ht htτ)
    (chartHeatLocalResidualSeriesColumn A H hA hH hApos hHpos ψ hψ LD t ht htτ)
    (tsupport ψ) (tsupport ψ) ψ.hasCompactSupport ψ.hasCompactSupport
    (chartHeatLocalResidualSeriesColumn_ae_eq A H hA hH hApos hHpos ψ hψ LD t ht htτ)
    htarget hsource hc hB hbound u

def chartHeatLocalDefectColumn (t : ℝ) (ht : 0 < t) (htτ : t ≤ τ) (y : ℂ) : ChartL2 :=
  (ContinuousLinearMap.id ℂ ChartL2 - M)
    (chartHeatLocalResidualSeriesColumn A H hA hH hApos hHpos ψ hψ LD t ht htτ y)

theorem chartHeatLocalDefectColumn_ae_eq
    (t : ℝ) (ht : 0 < t) (htτ : t ≤ τ) (y : ℂ) :
    (chartHeatLocalDefectColumn A H hA hH hApos hHpos ψ hψ LD t ht htτ y : ℂ → ℂ) =ᵐ[volume]
      fun x => F t x y := by
  let v := chartHeatLocalResidualSeriesColumn A H hA hH hApos hHpos ψ hψ LD t ht htτ y
  change ((v - M v : ChartL2) : ℂ → ℂ) =ᵐ[volume] _
  filter_upwards [Lp.coeFn_sub v (M v), chartCutoffL2Multiplier_ae_eq ψ ψ hψ hψ v,
    chartHeatLocalResidualSeriesColumn_ae_eq A H hA hH hApos hHpos ψ hψ LD t ht htτ y] with x hs hM hv
  rw [hs]
  simp only [Pi.sub_apply]
  rw [hM,hv]
  simp only [chartHeatLocalVolterraMultiplierDefect]
  ring

theorem chartHeatLocalDefectColumn_integrable
    {t : ℝ} (ht : 0 < t) (htτ : t ≤ τ) (u : ChartL2) :
    Integrable (fun y : ℂ => u y • chartHeatLocalDefectColumn A H hA hH hApos hHpos ψ hψ LD t ht htτ y) := by
  have hi := (ContinuousLinearMap.id ℂ ChartL2 - M).integrable_comp
    (chartHeatLocalResidualSeriesColumn_integrable A H hA hH hApos hHpos ψ hψ LD ht htτ u)
  simpa only [map_smul, chartHeatLocalDefectColumn] using hi

theorem chartHeatLocalVolterraDefectOperator_eq_integral_columns
    {t : ℝ} (ht : 0 < t) (htτ : t ≤ τ) (u : ChartL2) :
    chartHeatLocalVolterraDefectOperator A H hA hH hApos hHpos ψ hψ LD t u =
      ∫ y : ℂ, u y • chartHeatLocalDefectColumn A H hA hH hApos hHpos ψ hψ LD t ht htτ y := by
  change (ContinuousLinearMap.id ℂ ChartL2 - M) (Φ t u) = _
  rw [chartHeatLocalResidualResolvent_eq_integral_columns A H hA hH hApos hHpos ψ hψ LD ht htτ u,
    ← (ContinuousLinearMap.id ℂ ChartL2 - M).integral_comp_comm
      (chartHeatLocalResidualSeriesColumn_integrable A H hA hH hApos hHpos ψ hψ LD ht htτ u)]
  simp only [map_smul, chartHeatLocalDefectColumn]

theorem continuous_chartHeatLocalVolterraMultiplierDefect_fixedTime
    {t : ℝ} (ht : 0 < t) (htτ : t ≤ τ) :
    Continuous (fun p : ℂ × ℂ => F t p.1 p.2) := by
  have hψc : Continuous (fun p : ℂ × ℂ => (ψ p.1 : ℂ)) :=
    Complex.continuous_ofReal.comp (ψ.contDiff.continuous.comp continuous_fst)
  exact (continuous_const.sub (hψc.pow 2)).mul
    (continuous_chartHeatLocalResidualSeries_fixedTime A H hA hH hApos hHpos ψ hψ LD ht htτ)

end ArithCoh.Archimedean.AtlasPort.UHG.L