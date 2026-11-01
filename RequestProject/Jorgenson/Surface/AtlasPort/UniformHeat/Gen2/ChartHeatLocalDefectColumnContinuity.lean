module

public import RequestProject.Archimedean.ChartHeatLocalDefectColumns
public import RequestProject.Archimedean.ChartHeatLocalDefectColumnContinuity
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.Base
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.Base
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ChartHeatLocalDefectColumns
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ChartHeatLocalResidualResolvent
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ChartHeatLocalResidualResolventContinuity
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ChartHeatLocalVolterraDefectOperator

/-! Positive-time joint continuity of the actual local defect L2 columns.
The scalar series is used on compact positive strips and the genuine
compact representative DCT handles the L2 topology. -/

@[expose] public noncomputable section

open TopologicalSpace Set Filter MeasureTheory
open scoped ContDiff Distributions Topology

namespace ArithCoh.Archimedean.AtlasPort.UHG.L
private theorem continuousAt_compact_plane_representatives
    {ι : Type*} [TopologicalSpace ι] [FirstCountableTopology ι]
    (U : ι → ChartL2) (F : ι → ℂ → ℂ) (S : Set ℂ) (hS : IsCompact S)
    (hU : ∀ p, (U p : ℂ → ℂ) =ᵐ[volume] F p)
    (hzero : ∀ p x, x ∉ S → F p x = 0)
    {p : ι} {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ᶠ q in 𝓝 p, ∀ x, ‖F q x‖ ≤ B)
    (hb₀ : ∀ x, ‖F p x‖ ≤ B)
    (hc : ∀ x, ContinuousAt (fun q => F q x) p) : ContinuousAt U p := by
  let W : ℂ → ℝ := S.indicator (fun _ => B)
  have hWi : Integrable (fun x => W x ^ 2) := by
    have hi : Integrable (S.indicator (fun _ : ℂ => B^2)) :=
      (integrable_indicator_iff hS.measurableSet).mpr (integrableOn_const hS.measure_lt_top.ne)
    convert hi using 1
    funext x
    by_cases hx : x ∈ S
    · simp only [W, indicator_of_mem hx]
    · simp only [W, indicator_of_notMem hx, zero_pow (by decide : 2 ≠ 0)]
  have hW (q : ι) (hq : ∀ x, ‖F q x‖ ≤ B) (x : ℂ) : ‖F q x‖ ≤ W x := by
    by_cases hx : x ∈ S
    · simpa only [W,indicator_of_mem hx] using hq x
    · simp only [W,indicator_of_notMem hx,hzero q x hx,norm_zero,le_refl]
  exact tendsto_planeL2_of_dominated_representatives U (U p) F (F p) hU (hU p) W hWi
    (hb.mono fun q hq => Eventually.of_forall (hW q hq))
    (Eventually.of_forall (hW p hb₀)) (Eventually.of_forall hc)

variable {Ω : Opens ℂ} (A H : ℂ → ℝ)
  (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
  (hApos : ∀ z ∈ Ω, 0 < A z) (hHpos : ∀ z ∈ Ω, 0 < H z)
  (ψ : 𝓓(Ω, ℝ)) (hψ : ∀ z, ‖ψ z‖ ≤ 1)
  (LD : LocalEnvelopeData A H hA hH hApos hHpos ψ hψ)

local notation "E" => chartHeatLocalizedFullResidual A H hA hH hApos hHpos ψ
local notation "Phi" => measureHeatResidualSum volume E
local notation "τ" => chartHeatLocalResidualResolventTime A H hA hH hApos hHpos ψ hψ LD
local notation "M" => chartCutoffL2Multiplier ψ ψ hψ hψ
local notation "Fcol" => chartHeatLocalDefectColumn A H hA hH hApos hHpos ψ hψ LD
local notation "Pcol" => chartHeatLocalResidualSeriesColumn A H hA hH hApos hHpos ψ hψ LD

theorem continuous_chartHeatLocalResidualSeriesColumn_positive :
    Continuous (fun p : (Ioc 0 τ) × ℂ => Pcol p.1 p.1.property.1 p.1.property.2 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let δ : ℝ := p.1 / 2
  have hδ : 0 < δ := half_pos p.1.property.1
  have hδp : δ < (p.1 : ℝ) := half_lt_self p.1.property.1
  have hδτ : δ ≤ τ := hδp.le.trans p.1.property.2
  have hstrip := chartHeatLocalResidualSeries_stripContinuous A H hA hH hApos hHpos ψ hψ LD δ hδ
  let S : Set ℂ := tsupport ψ
  have hcompact : IsCompact (Icc δ τ ×ˢ (S ×ˢ S)) :=
    isCompact_Icc.prod (ψ.hasCompactSupport.prod ψ.hasCompactSupport)
  obtain ⟨B,hB⟩ := hcompact.bddAbove_image
    (hstrip.norm.mono (fun q hq => hq.1))
  have hbound (r : ℝ) (hr : r ∈ Icc δ τ) (x y : ℂ) : ‖Phi r x y‖ ≤ max B 0 := by
    by_cases hx : x ∈ S
    · by_cases hy : y ∈ S
      · exact (hB (mem_image_of_mem _ (show (r,x,y) ∈ Icc δ τ ×ˢ (S ×ˢ S) from ⟨hr,hx,hy⟩))).trans
          (le_max_left _ _)
      · rw [chartHeatLocalResidualSeries_source_zero A H hA hH hApos hHpos ψ r hy x,norm_zero]
        exact le_max_right _ _
    · rw [chartHeatLocalResidualSeries_target_zero A H hA hH hApos hHpos ψ r hx y,norm_zero]
      exact le_max_right _ _
  have hevent : ∀ᶠ q : (Ioc 0 τ) × ℂ in 𝓝 p, δ < (q.1 : ℝ) :=
    (continuous_subtype_val.comp continuous_fst).continuousAt (Ioi_mem_nhds hδp)
  apply continuousAt_compact_plane_representatives
    (fun q : (Ioc 0 τ) × ℂ => Pcol q.1 q.1.property.1 q.1.property.2 q.2)
    (fun q x => Phi q.1 x q.2) S ψ.hasCompactSupport
    (fun q => chartHeatLocalResidualSeriesColumn_ae_eq A H hA hH hApos hHpos ψ hψ LD
      q.1 q.1.property.1 q.1.property.2 q.2)
    (fun q x hx => chartHeatLocalResidualSeries_target_zero A H hA hH hApos hHpos ψ q.1 hx q.2)
    (le_max_right B 0)
  · exact hevent.mono fun q hq x => hbound q.1 ⟨hq.le,q.1.property.2⟩ x q.2
  · exact fun x => hbound p.1 ⟨hδp.le,p.1.property.2⟩ x p.2
  · intro x
    have hc : Continuous (fun q : (Ioc 0 τ) × ℂ => Phi (max δ q.1) x q.2) :=
      hstrip.comp_continuous
        (show Continuous (fun q : (Ioc 0 τ) × ℂ => (max δ (q.1 : ℝ),x,q.2)) from by fun_prop)
        (fun q => ⟨le_max_left _ _,max_le hδτ q.1.property.2⟩)
    apply hc.continuousAt.congr_of_eventuallyEq
    exact hevent.mono fun q hq => by simp only [max_eq_right hq.le]

theorem continuous_chartHeatLocalDefectColumn_positive :
    Continuous (fun p : (Ioc 0 τ) × ℂ => Fcol p.1 p.1.property.1 p.1.property.2 p.2) :=
  (ContinuousLinearMap.id ℂ ChartL2 - M).continuous.comp
    (continuous_chartHeatLocalResidualSeriesColumn_positive A H hA hH hApos hHpos ψ hψ LD)

end ArithCoh.Archimedean.AtlasPort.UHG.L