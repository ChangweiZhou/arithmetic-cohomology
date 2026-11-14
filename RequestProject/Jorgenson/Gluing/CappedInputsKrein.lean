module

public import RequestProject.Jorgenson.Gluing.CappedDensitySplit
public import RequestProject.Jorgenson.Gluing.CappedHSDiag
public import RequestProject.Jorgenson.Gluing.ConvergenceCappedInputs

/-!
# Capped inputs, part 1: the Krein spectral inputs of the matched capped base (T5)

The matched capped cut `matchedCappedCut₂` (cut radii `r₁ ≠ r₂` allowed, collars
`[√2·capRadius L, 1/4]` in both marked charts) is a `FlatTwoChartCut`, so its Poisson operator is
Hilbert–Schmidt by `FlatTwoChartCut.isHilbertSchmidt_P`; `twoChart_kreinSpectralInputs` then gives
the hypothesis list.

* **`matchedCapForm_kreinSpectralInputs`**: `KreinSpectralInputs` for `matchedCapForm … Pc` at
  every `s > 0`, unconditionally, with closed heat trace twice the AtlasPort heat trace;
* `matchedCapSc`: a chosen such datum;
* **`hδ_nsFibres_matched''`**: `hδ` for two NS fibres and their matched capped bases with the
  capped spectral inputs discharged. Residual inputs: the fibre spectral inputs and the exterior
  isometries `IX₁`, `IX₀`.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace Real ContDiff Topology Manifold
open Set Filter MeasureTheory Metric
open ArithCoh.Archimedean.AtlasPort
open ArithCoh.Jorgenson.Gluing.KreinAtlas ArithCoh.Jorgenson.Gluing.NeckTrace
open ArithCoh.Jorgenson.Gluing.Krein ArithCoh.Jorgenson.Gluing.KerForm
open ArithCoh.Jorgenson.Gluing.CollarDtN ArithCoh.Jorgenson.Gluing.CappedHS
open ArithCoh.Jorgenson.Gluing.DirichletCancel ArithCoh.Jorgenson.Gluing.SpectralInputs
open ArithCoh.Jorgenson.Gluing.DirichletConcrete ArithCoh.Archimedean.HeatZetaBridge
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.Conformal ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration.SpinGeometry
open ArithCoh.Jorgenson.Gluing.Nuclear ArithCoh.Jorgenson.Gluing.HilbertSchmidt

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.CappedSplit

section Matched

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  (B : BaseCharts X) (S : FiniteHolAtlas X)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))
  (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
  (P : SpinAtlas S) (L : ℝ) {r₁ r₂ : ℝ}
  (h₁ : Real.sqrt 2 * capRadius L < r₁) (h₁' : r₁ < 1 / 4)
  (h₂ : Real.sqrt 2 * capRadius L < r₂) (h₂' : r₂ < 1 / 4)
  (Pt : ComplexFibreFiniteFramePartition (spinLineAtlas P))

/-- **The Poisson operator of the matched capped form is Hilbert–Schmidt** (unequal radii). -/
theorem matchedCapForm_isHilbertSchmidt_P {s : ℝ} (hs : 0 < s) :
    IsHilbertSchmidt
      ((matchedCapForm B S hcharts A e₁ e₂ he₁ he₂ P L h₁ h₁' h₂ h₂' Pt).toFormData s hs).poisson := by
  have hP := (matchedCappedCut₂ B S hcharts A e₁ e₂ he₁ he₂ P L h₁ h₁' h₂ h₂').isHilbertSchmidt_P
    Pt hs
  rw [ClosedForm.P_of_pos _ hs] at hP
  exact hP

/-- **The Krein spectral inputs of the matched capped base, unconditionally** (cut radii
`r₁`, `r₂` arbitrary in `(√2·capRadius L, 1/4)`): the closed heat trace is twice the AtlasPort
heat trace. -/
theorem matchedCapForm_kreinSpectralInputs {s : ℝ} (hs : 0 < s) :
    ∃ S' : KreinSpectralInputs (matchedCapForm B S hcharts A e₁ e₂ he₁ he₂ P L h₁ h₁' h₂ h₂' Pt)
        s hs,
      ∀ u, 0 < u → spectralTrace S'.ℓ u =
        2 * spectralTrace (complexFibreIntegratedResolventBasisLaplacianEigenvalue
          (spinLineAtlas P) Pt (matchedCappedSpinArea B S hcharts A e₁ e₂ he₁ he₂ P L)
          (matchedCappedSpinMetric B S hcharts A e₁ e₂ he₁ he₂ P L)) u :=
  twoChart_kreinSpectralInputs Pt _ _ _ hs
    (matchedCapForm_isHilbertSchmidt_P B S hcharts A e₁ e₂ he₁ he₂ P L h₁ h₁' h₂ h₂' Pt hs)

/-- A chosen `KreinSpectralInputs` datum for the matched capped base. -/
def matchedCapSc {s : ℝ} (hs : 0 < s) :
    KreinSpectralInputs (matchedCapForm B S hcharts A e₁ e₂ he₁ he₂ P L h₁ h₁' h₂ h₂' Pt) s hs :=
  (matchedCapForm_kreinSpectralInputs B S hcharts A e₁ e₂ he₁ he₂ P L h₁ h₁' h₂ h₂' Pt hs).choose

theorem matchedCapSc_trace {s : ℝ} (hs : 0 < s) {u : ℝ} (hu : 0 < u) :
    spectralTrace (matchedCapSc B S hcharts A e₁ e₂ he₁ he₂ P L h₁ h₁' h₂ h₂' Pt hs).ℓ u =
      2 * spectralTrace (complexFibreIntegratedResolventBasisLaplacianEigenvalue
        (spinLineAtlas P) Pt (matchedCappedSpinArea B S hcharts A e₁ e₂ he₁ he₂ P L)
        (matchedCappedSpinMetric B S hcharts A e₁ e₂ he₁ he₂ P L)) u :=
  (matchedCapForm_kreinSpectralInputs B S hcharts A e₁ e₂ he₁ he₂ P L h₁ h₁' h₂ h₂' Pt
    hs).choose_spec u hu

end Matched

section Hδ

variable {X₁ : Type} [TopologicalSpace X₁] [T2Space X₁] [ChartedSpace ℂ X₁]
  [IsManifold complexModel ∞ X₁] [CompactSpace X₁]
  (B₁ : BaseCharts X₁) (τ₁ : Parameter) (S₁ : FiniteHolAtlas X₁) (P₁ : SpinAtlas S₁)
  (e₁₁ e₂₁ : S₁.ι) (he₁₁ : S₁.chart e₁₁ = B₁.first) (he₂₁ : S₁.chart e₂₁ = B₁.second)
  (hcharts₁ : ∀ i, S₁.chart i ∈ complexGroupoid.maximalAtlas X₁)
  (A₁ : AtlasMetric (baseMetricChart (X := X₁)))
  (Pt₁ : ComplexFibreFiniteFramePartition
    (plumbingSpinLineAtlas B₁ τ₁ S₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ hcharts₁))
  (Pc₁ : ComplexFibreFiniteFramePartition (spinLineAtlas P₁))
variable {X₀ : Type} [TopologicalSpace X₀] [T2Space X₀] [ChartedSpace ℂ X₀]
  [IsManifold complexModel ∞ X₀] [CompactSpace X₀]
  (B₀ : BaseCharts X₀) (τ₀ : Parameter) (S₀ : FiniteHolAtlas X₀) (P₀ : SpinAtlas S₀)
  (e₁₀ e₂₀ : S₀.ι) (he₁₀ : S₀.chart e₁₀ = B₀.first) (he₂₀ : S₀.chart e₂₀ = B₀.second)
  (hcharts₀ : ∀ i, S₀.chart i ∈ complexGroupoid.maximalAtlas X₀)
  (A₀ : AtlasMetric (baseMetricChart (X := X₀)))
  (Pt₀ : ComplexFibreFiniteFramePartition
    (plumbingSpinLineAtlas B₀ τ₀ S₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ hcharts₀))
  (Pc₀ : ComplexFibreFiniteFramePartition (spinLineAtlas P₀))
variable {ρ₁ ρ₂ : ℝ} (h₁₁ : 4 * ‖τ₁.value‖ < ρ₁) (h₁₀ : 4 * ‖τ₀.value‖ < ρ₁) (h₁₂ : ρ₁ < ρ₂)
  (h₂ : ρ₂ < 1 / 4)
variable (L : ℝ) {r₁ r₂ : ℝ}
  (k₁ : Real.sqrt 2 * capRadius L < r₁) (k₁' : r₁ < 1 / 4)
  (k₂ : Real.sqrt 2 * capRadius L < r₂) (k₂' : r₂ < 1 / 4)

/-- **`hδ` for two NS fibres and their matched capped bases, capped spectral inputs
discharged** (`Sc₁`, `Sc₀` are the chosen `matchedCapSc`). Residual inputs: the fibre spectral
inputs `Sf₁`, `Sf₀` and the exterior isometries `IX₁`, `IX₀`. -/
theorem hδ_nsFibres_matched'' {s : ℝ} (hs : 0 < s)
    (Sf₁ : KreinSpectralInputs (nsForm B₁ τ₁ S₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ hcharts₁ A₁ Pt₁ h₁₁ h₁₂ h₂)
      s hs)
    (Sf₀ : KreinSpectralInputs (nsForm B₀ τ₀ S₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ hcharts₀ A₀ Pt₀ h₁₀ h₁₂ h₂)
      s hs)
    (IX₁ : KerIso (nsOutside B₁ τ₁ S₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ hcharts₁ A₁ Pt₁ h₁₁ h₁₂ h₂)
      (matchedCapOutside B₁ S₁ hcharts₁ A₁ e₁₁ e₂₁ he₁₁ he₂₁ P₁ L k₁ k₁' k₂ k₂' Pc₁))
    (IX₀ : KerIso (nsOutside B₀ τ₀ S₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ hcharts₀ A₀ Pt₀ h₁₀ h₁₂ h₂)
      (matchedCapOutside B₀ S₀ hcharts₀ A₀ e₁₀ e₂₀ he₁₀ he₂₀ P₀ L k₁ k₁' k₂ k₂' Pc₀)) :
    ∀ t, 0 < t → spectralTrace Sf₁.m t - spectralTrace Sf₀.m t -
      spectralTrace (matchedCapSc B₁ S₁ hcharts₁ A₁ e₁₁ e₂₁ he₁₁ he₂₁ P₁ L k₁ k₁' k₂ k₂' Pc₁
        hs).m t +
      spectralTrace (matchedCapSc B₀ S₀ hcharts₀ A₀ e₁₀ e₂₀ he₁₀ he₂₀ P₀ L k₁ k₁' k₂ k₂' Pc₀
        hs).m t = 0 :=
  hδ_nsFibres_matched' B₁ τ₁ S₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ hcharts₁ A₁ Pt₁ Pc₁
    B₀ τ₀ S₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ hcharts₀ A₀ Pt₀ Pc₀ h₁₁ h₁₀ h₁₂ h₂ L k₁ k₁' k₂ k₂' hs Sf₁ Sf₀
    (matchedCapSc B₁ S₁ hcharts₁ A₁ e₁₁ e₂₁ he₁₁ he₂₁ P₁ L k₁ k₁' k₂ k₂' Pc₁ hs)
    (matchedCapSc B₀ S₀ hcharts₀ A₀ e₁₀ e₂₀ he₁₀ he₂₀ P₀ L k₁ k₁' k₂ k₂' Pc₀ hs) IX₁ IX₀

end Hδ

end ArithCoh.Jorgenson.Gluing.CappedSplit
