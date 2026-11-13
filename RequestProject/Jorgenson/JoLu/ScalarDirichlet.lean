module

public import RequestProject.Jorgenson.JoLu.ScalarForms
public import RequestProject.Jorgenson.Gluing.DirichletConcreteIso

/-!
# R3c: Dirichlet cancellation `hδ` for the scalar gate

The abstract cancellation `KerForm.hδ_of_kerSplittings` (target T5 of the spin chain) does not
depend on the operator: it uses only `KerClosedSplitting`s of the four cut forms and isometries of
their pieces. The annulus model `CollarDtN.annulusKerClosedForm τ hL` is twist-generic. This file
specializes the abstract cancellation to the scalar gate:

* `scalarAnn ρ₁ ρ₂`: the **twist-0** flat annulus `annulusKerClosedForm 0`, of length
  `log(ρ₂/ρ₁)`, between the two cut circles of the scalar fibre form;
* **`hδ_twoCircle_twoChart`**: for *any* two AtlasPort surfaces with two-circle cuts (fibres) and
  any two with two-chart cuts (capped bases), with any `KreinSpectralInputs` on the four forms,
  the Dirichlet heat traces cancel in `Σ±` once the following are given: splittings of the
  fibres into an outside piece and the **same** annulus model, splittings of the capped bases into
  an outside piece and a cap pair, an isometry of the cap pairs, and isometries
  `X°(fibre) ≅ X°(capped base)`. `DirichletDense` and the annulus isometry are discharged.
* **`scalar_hδ`**: the instance on the four scalar forms `scalarFibreForm`, `scalarCappedForm`.

The remaining R3c residuals are the concrete scalar splittings: the twist-0 analogues of
`DirichletConcrete.nsKerSplitting` (`CollarDtNRestrictionMap/Energy/Split`) and of the capped
splitting (`CappedSplit*`), together with the `X°` isometries (`ExteriorTransfer*`, metric-level).
-/

@[expose] public noncomputable section

open Set Filter Topology
open scoped ContDiff Manifold

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.JoLu.ScalarDirichlet

open ArithCoh.Archimedean ArithCoh.Archimedean.AtlasPort ArithCoh.Archimedean.HeatZetaBridge
open ArithCoh.Jorgenson.Gluing ArithCoh.Jorgenson.Gluing.CollarDtN
open ArithCoh.Jorgenson.Gluing.Krein ArithCoh.Jorgenson.Gluing.KerForm
open ArithCoh.Jorgenson.Gluing.CappedHS ArithCoh.Jorgenson.Gluing.SpectralInputs
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.Conformal ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.JoLu.ScalarForms

theorem annLength_pos' {ρ₁ ρ₂ : ℝ} (hρ : 0 < ρ₁) (h₁₂ : ρ₁ < ρ₂) : 0 < Real.log (ρ₂ / ρ₁) :=
  Real.log_pos ((one_lt_div hρ).2 h₁₂)

/-- **The twist-0 flat annulus** between `|z| = ρ₁` and `|z| = ρ₂`. -/
abbrev scalarAnn {ρ₁ ρ₂ : ℝ} (hρ : 0 < ρ₁) (h₁₂ : ρ₁ < ρ₂) :=
  annulusKerClosedForm 0 (annLength_pos' hρ h₁₂)

/-! ### The abstract cancellation for two-circle / two-chart cuts -/

section Abstract

variable {𝔐₁ 𝔐₀ 𝔐₁' 𝔐₀' : Type}
  [TopologicalSpace 𝔐₁] [CompactSpace 𝔐₁] [T2Space 𝔐₁]
  [TopologicalSpace 𝔐₀] [CompactSpace 𝔐₀] [T2Space 𝔐₀]
  [TopologicalSpace 𝔐₁'] [CompactSpace 𝔐₁'] [T2Space 𝔐₁']
  [TopologicalSpace 𝔐₀'] [CompactSpace 𝔐₀'] [T2Space 𝔐₀']
  {𝔛₁ : LineAtlas 𝔐₁} {𝔛₀ : LineAtlas 𝔐₀} {𝔛₁' : LineAtlas 𝔐₁'} {𝔛₀' : LineAtlas 𝔐₀'}
  (P₁ : ComplexFibreFiniteFramePartition 𝔛₁) (A₁ : ComplexFibreSmoothAreaDensity 𝔛₁)
  (H₁ : ComplexFibreSmoothLineCoefficientMetric 𝔛₁) (T₁ : TwoCircleCut 𝔛₁)
  (P₀ : ComplexFibreFiniteFramePartition 𝔛₀) (A₀ : ComplexFibreSmoothAreaDensity 𝔛₀)
  (H₀ : ComplexFibreSmoothLineCoefficientMetric 𝔛₀) (T₀ : TwoCircleCut 𝔛₀)
  (P₁' : ComplexFibreFiniteFramePartition 𝔛₁') (A₁' : ComplexFibreSmoothAreaDensity 𝔛₁')
  (H₁' : ComplexFibreSmoothLineCoefficientMetric 𝔛₁') (T₁' : TwoChartCut 𝔛₁')
  (P₀' : ComplexFibreFiniteFramePartition 𝔛₀') (A₀' : ComplexFibreSmoothAreaDensity 𝔛₀')
  (H₀' : ComplexFibreSmoothLineCoefficientMetric 𝔛₀') (T₀' : TwoChartCut 𝔛₀')

/-- **`hδ` for two two-circle-cut fibres and two two-chart-cut capped bases.** Both fibre forms
split off the same annulus model `Fa`; `DirichletDense` and the annulus isometry are proved. -/
theorem hδ_twoCircle_twoChart {s : ℝ} (hs : 0 < s)
    (Sf₁ : KreinSpectralInputs (twoCircleClosedForm P₁ A₁ H₁ T₁) s hs)
    (Sf₀ : KreinSpectralInputs (twoCircleClosedForm P₀ A₀ H₀ T₀) s hs)
    (Sc₁ : KreinSpectralInputs (twoChartClosedForm P₁' A₁' H₁' T₁') s hs)
    (Sc₀ : KreinSpectralInputs (twoChartClosedForm P₀' A₀' H₀' T₀') s hs)
    {Vo₁ Vo₀ Va Wo₁ Wc₁ Wo₀ Wc₀ : Type*}
    [NormedAddCommGroup Vo₁] [InnerProductSpace ℝ Vo₁] [CompleteSpace Vo₁]
    [NormedAddCommGroup Vo₀] [InnerProductSpace ℝ Vo₀] [CompleteSpace Vo₀]
    [NormedAddCommGroup Va] [InnerProductSpace ℝ Va] [CompleteSpace Va]
    [NormedAddCommGroup Wo₁] [InnerProductSpace ℝ Wo₁] [CompleteSpace Wo₁]
    [NormedAddCommGroup Wc₁] [InnerProductSpace ℝ Wc₁] [CompleteSpace Wc₁]
    [NormedAddCommGroup Wo₀] [InnerProductSpace ℝ Wo₀] [CompleteSpace Wo₀]
    [NormedAddCommGroup Wc₀] [InnerProductSpace ℝ Wc₀] [CompleteSpace Wc₀]
    {Fo₁ : KerClosedForm Vo₁ TwoCircleTraceSpace} {Fo₀ : KerClosedForm Vo₀ TwoCircleTraceSpace}
    {Fa : KerClosedForm Va TwoCircleTraceSpace}
    {Go₁ : KerClosedForm Wo₁ TwoCircleTraceSpace} {Gc₁ : KerClosedForm Wc₁ TwoCircleTraceSpace}
    {Go₀ : KerClosedForm Wo₀ TwoCircleTraceSpace} {Gc₀ : KerClosedForm Wc₀ TwoCircleTraceSpace}
    (Xf₁ : KerClosedSplitting (KerClosedForm.ofClosedForm (twoCircleClosedForm P₁ A₁ H₁ T₁))
      Fo₁ Fa)
    (Xf₀ : KerClosedSplitting (KerClosedForm.ofClosedForm (twoCircleClosedForm P₀ A₀ H₀ T₀))
      Fo₀ Fa)
    (Xc₁ : KerClosedSplitting (KerClosedForm.ofClosedForm (twoChartClosedForm P₁' A₁' H₁' T₁'))
      Go₁ Gc₁)
    (Xc₀ : KerClosedSplitting (KerClosedForm.ofClosedForm (twoChartClosedForm P₀' A₀' H₀' T₀'))
      Go₀ Gc₀)
    (ICap : KerIso Gc₁ Gc₀) (IX₁ : KerIso Fo₁ Go₁) (IX₀ : KerIso Fo₀ Go₀) :
    ∀ t, 0 < t → spectralTrace Sf₁.m t - spectralTrace Sf₀.m t - spectralTrace Sc₁.m t +
      spectralTrace Sc₀.m t = 0 :=
  hδ_of_kerSplittings hs Xf₁ Xf₀ Xc₁ Xc₀
    (twoCircle_dirichletDense P₁ A₁ H₁ T₁ hs) (twoCircle_dirichletDense P₀ A₀ H₀ T₀ hs)
    (twoChart_dirichletDense P₁' A₁' H₁' T₁' hs) (twoChart_dirichletDense P₀' A₀' H₀' T₀' hs)
    Sf₁.c Sf₀.c Sc₁.c Sc₀.c Sf₁.m Sf₀.m Sc₁.m Sc₀.m Sf₁.hGD Sf₀.hGD Sc₁.hGD Sc₀.hGD
    (KerIso.refl Fa) ICap IX₁ IX₀ Sf₁.hθD Sf₀.hθD Sc₁.hθD Sc₀.hθD

end Abstract

/-! ### The scalar gate instance -/

theorem rho₁_pos (τ : Parameter) {ρ₁ : ℝ} (h₁ : 4 * ‖τ.value‖ < ρ₁) : 0 < ρ₁ := by
  have := norm_nonneg τ.value; linarith

section Scalar

variable {X₁ : Type} [TopologicalSpace X₁] [T2Space X₁] [ChartedSpace ℂ X₁]
  [IsManifold complexModel ∞ X₁] [CompactSpace X₁]
  {X₀ : Type} [TopologicalSpace X₀] [T2Space X₀] [ChartedSpace ℂ X₀]
  [IsManifold complexModel ∞ X₀] [CompactSpace X₀]
  (B₁ : BaseCharts X₁) (S₁ : FiniteHolAtlas X₁)
  (hcharts₁ : ∀ i, S₁.chart i ∈ complexGroupoid.maximalAtlas X₁)
  (hfirst₁ : B₁.first ∈ complexGroupoid.maximalAtlas X₁)
  (hsecond₁ : B₁.second ∈ complexGroupoid.maximalAtlas X₁)
  (A₁ : AtlasMetric (baseMetricChart (X := X₁)))
  (e₁₁ e₂₁ : S₁.ι) (he₁₁ : S₁.chart e₁₁ = B₁.first) (he₂₁ : S₁.chart e₂₁ = B₁.second)
  (B₀ : BaseCharts X₀) (S₀ : FiniteHolAtlas X₀)
  (hcharts₀ : ∀ i, S₀.chart i ∈ complexGroupoid.maximalAtlas X₀)
  (hfirst₀ : B₀.first ∈ complexGroupoid.maximalAtlas X₀)
  (hsecond₀ : B₀.second ∈ complexGroupoid.maximalAtlas X₀)
  (A₀ : AtlasMetric (baseMetricChart (X := X₀)))
  (e₁₀ e₂₀ : S₀.ι) (he₁₀ : S₀.chart e₁₀ = B₀.first) (he₂₀ : S₀.chart e₂₀ = B₀.second)
  (τ : Parameter) (L : ℝ)
  {ρ₁ ρ₂ : ℝ} (h₁ : 4 * ‖τ.value‖ < ρ₁) (h₁₂ : ρ₁ < ρ₂) (h₂ : ρ₂ < 1 / 4)
  {r₀ : ℝ} (k₁ : Real.sqrt 2 * capRadius L < r₀) (k₂ : r₀ < 1 / 4)

/-- **R3c for the scalar gate**, modulo the concrete splittings: the scalar fibre forms split off
the twist-0 annulus `scalarAnn`, the scalar capped forms split off cap pairs, with an isometry of
the cap pairs and `X°` isometries. -/
theorem scalar_hδ {s : ℝ} (hs : 0 < s)
    (Sf₁ : KreinSpectralInputs
      (scalarFibreForm B₁ τ S₁ hcharts₁ hfirst₁ hsecond₁ A₁ h₁ h₁₂ h₂) s hs)
    (Sf₀ : KreinSpectralInputs
      (scalarFibreForm B₀ τ S₀ hcharts₀ hfirst₀ hsecond₀ A₀ h₁ h₁₂ h₂) s hs)
    (Sc₁ : KreinSpectralInputs
      (scalarCappedForm B₁ S₁ hcharts₁ A₁ e₁₁ e₂₁ he₁₁ he₂₁ L k₁ k₂) s hs)
    (Sc₀ : KreinSpectralInputs
      (scalarCappedForm B₀ S₀ hcharts₀ A₀ e₁₀ e₂₀ he₁₀ he₂₀ L k₁ k₂) s hs)
    {Vo₁ Vo₀ Wo₁ Wc₁ Wo₀ Wc₀ : Type*}
    [NormedAddCommGroup Vo₁] [InnerProductSpace ℝ Vo₁] [CompleteSpace Vo₁]
    [NormedAddCommGroup Vo₀] [InnerProductSpace ℝ Vo₀] [CompleteSpace Vo₀]
    [NormedAddCommGroup Wo₁] [InnerProductSpace ℝ Wo₁] [CompleteSpace Wo₁]
    [NormedAddCommGroup Wc₁] [InnerProductSpace ℝ Wc₁] [CompleteSpace Wc₁]
    [NormedAddCommGroup Wo₀] [InnerProductSpace ℝ Wo₀] [CompleteSpace Wo₀]
    [NormedAddCommGroup Wc₀] [InnerProductSpace ℝ Wc₀] [CompleteSpace Wc₀]
    {Fo₁ : KerClosedForm Vo₁ TwoCircleTraceSpace} {Fo₀ : KerClosedForm Vo₀ TwoCircleTraceSpace}
    {Go₁ : KerClosedForm Wo₁ TwoCircleTraceSpace} {Gc₁ : KerClosedForm Wc₁ TwoCircleTraceSpace}
    {Go₀ : KerClosedForm Wo₀ TwoCircleTraceSpace} {Gc₀ : KerClosedForm Wc₀ TwoCircleTraceSpace}
    (Xf₁ : KerClosedSplitting (KerClosedForm.ofClosedForm
      (scalarFibreForm B₁ τ S₁ hcharts₁ hfirst₁ hsecond₁ A₁ h₁ h₁₂ h₂)) Fo₁
      (scalarAnn (rho₁_pos τ h₁) h₁₂))
    (Xf₀ : KerClosedSplitting (KerClosedForm.ofClosedForm
      (scalarFibreForm B₀ τ S₀ hcharts₀ hfirst₀ hsecond₀ A₀ h₁ h₁₂ h₂)) Fo₀
      (scalarAnn (rho₁_pos τ h₁) h₁₂))
    (Xc₁ : KerClosedSplitting (KerClosedForm.ofClosedForm
      (scalarCappedForm B₁ S₁ hcharts₁ A₁ e₁₁ e₂₁ he₁₁ he₂₁ L k₁ k₂)) Go₁ Gc₁)
    (Xc₀ : KerClosedSplitting (KerClosedForm.ofClosedForm
      (scalarCappedForm B₀ S₀ hcharts₀ A₀ e₁₀ e₂₀ he₁₀ he₂₀ L k₁ k₂)) Go₀ Gc₀)
    (ICap : KerIso Gc₁ Gc₀) (IX₁ : KerIso Fo₁ Go₁) (IX₀ : KerIso Fo₀ Go₀) :
    ∀ t, 0 < t → spectralTrace Sf₁.m t - spectralTrace Sf₀.m t - spectralTrace Sc₁.m t +
      spectralTrace Sc₀.m t = 0 :=
  hδ_twoCircle_twoChart _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs Sf₁ Sf₀ Sc₁ Sc₀ Xf₁ Xf₀ Xc₁ Xc₀
    ICap IX₁ IX₀

end Scalar

end ArithCoh.Jorgenson.JoLu.ScalarDirichlet
