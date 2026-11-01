module

public import RequestProject.Jorgenson.Gluing.NeckTraceSurj
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinAnalyticData

/-!
# The neck circle of a plumbing fibre (gluing route, item B4b, part 5)

Concrete instances of `NeckCircle` on the plumbing fibres `Fiber B τ`, in the neck chart
`Sum.inr ()` (target `τ.neck = {|τ| < |z| < 1}`), for a cut radius `4|τ| < r₀ < 1/4`, with collar
annulus `{4|τ| ≤ |z| ≤ 1/4}`. This is the central region where the flat-neck density is exactly
the flat cylinder `|dz|²/|z|²` (`flatNeckDensity_central`).

* `plumbingSpinNeckCircle`: on the plumbing **spin** line `plumbingSpinLineAtlas` (the line of
  `flatFibreSpinLogDet`), twist `τ = ½` (NS);
* `plumbingScalarNeckCircle`: on the scalar line `plumbingLineAtlas`, twist `0`;
* `plumbingSpinNeckClosedForm`: the AtlasPort Krein form of the spin fibre (any partition, area
  density and line metric, e.g. Codex's or the flat-neck ones) with trace on `{|z| = r₀}`.

Neither the trace map nor its surjectivity uses flatness: they only need a closed annulus inside a
chart. Flatness enters later, in the explicit DtN maps.
-/

@[expose] public noncomputable section

open Set ArithCoh.Archimedean.AtlasPort
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration.SpinGeometry ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.Differentials
open scoped ContDiff Manifold

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.NeckTrace

theorem annulus_subset_neck (τ : Parameter) {r₂ : ℝ} (hr₂ : r₂ < 1) :
    annulus (4 * ‖τ.value‖) r₂ ⊆ τ.neck := by
  intro z hz
  have h0 : 0 < ‖τ.value‖ := norm_pos_iff.mpr τ.nonzero
  change ‖τ.value‖ < ‖z‖ ∧ ‖z‖ < 1
  exact ⟨by linarith [hz.1], by linarith [hz.2]⟩

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
variable (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X) (P : SpinAtlas S)
variable (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
variable (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)

theorem plumbingSpinLineAtlas_neck_target :
    (complexFibreLineFrameChart (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts)
      (Sum.inr ())).target = τ.neck :=
  Gluing.differentialChart_neck_target B τ S

/-- **The NS neck circle of the plumbing spin line**: chart `Sum.inr ()`, collar
`{4|τ| ≤ |z| ≤ 1/4}`, cut `{|z| = r₀}`, twist `½`. -/
def plumbingSpinNeckCircle (r₀ : ℝ) (h₁ : 4 * ‖τ.value‖ < r₀) (h₂ : r₀ < 1 / 4) :
    NeckCircle (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) where
  j := Sum.inr ()
  r₁ := 4 * ‖τ.value‖
  r₀ := r₀
  r₂ := 1 / 4
  pos := by have := norm_pos_iff.mpr τ.nonzero; positivity
  lt₁ := h₁
  lt₂ := h₂
  sub := by
    rw [plumbingSpinLineAtlas_neck_target]
    exact annulus_subset_neck τ (by norm_num)
  τ := 1 / 2
  τ_nonneg := by norm_num
  τ_le := by norm_num

/-- **The concrete Krein form of the spin fibre**, cut along `{|z| = r₀}` in the neck. -/
def plumbingSpinNeckClosedForm (r₀ : ℝ) (h₁ : 4 * ‖τ.value‖ < r₀) (h₂ : r₀ < 1 / 4)
    (Pt : ComplexFibreFiniteFramePartition (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts))
    (Ar : ComplexFibreSmoothAreaDensity (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts))
    (Hm : ComplexFibreSmoothLineCoefficientMetric
      (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts)) :=
  neckClosedForm (plumbingSpinNeckCircle B τ S P e₁ e₂ he₁ he₂ hcharts r₀ h₁ h₂) Pt Ar Hm

/-- The same with Codex's plumbing spin partition, grafted area and spin metric. -/
def plumbingSpinNeckClosedForm₀ (A : AtlasMetric (baseMetricChart (X := X))) (r₀ : ℝ)
    (h₁ : 4 * ‖τ.value‖ < r₀) (h₂ : r₀ < 1 / 4) :=
  plumbingSpinNeckClosedForm B τ S P e₁ e₂ he₁ he₂ hcharts r₀ h₁ h₂
    (plumbingSpinAnalyticPartition B τ S P e₁ e₂ he₁ he₂ hcharts)
    (plumbingSpinAnalyticArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
    (plumbingSpinAnalyticMetric B τ S P e₁ e₂ he₁ he₂ hcharts A)

variable (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
  (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))

theorem plumbingLineAtlas_neck_target :
    (complexFibreLineFrameChart (plumbingLineAtlas B τ S hcharts hfirst hsecond A)
      (Sum.inr ())).target = τ.neck :=
  Gluing.metricChart_neck_target B τ

/-- **The scalar neck circle** (twist `0`). -/
def plumbingScalarNeckCircle (r₀ : ℝ) (h₁ : 4 * ‖τ.value‖ < r₀) (h₂ : r₀ < 1 / 4) :
    NeckCircle (plumbingLineAtlas B τ S hcharts hfirst hsecond A) where
  j := Sum.inr ()
  r₁ := 4 * ‖τ.value‖
  r₀ := r₀
  r₂ := 1 / 4
  pos := by have := norm_pos_iff.mpr τ.nonzero; positivity
  lt₁ := h₁
  lt₂ := h₂
  sub := by
    rw [plumbingLineAtlas_neck_target]
    exact annulus_subset_neck τ (by norm_num)
  τ := 0
  τ_nonneg := le_rfl
  τ_le := zero_le_one

/-- The scalar Krein form with Codex's plumbing partition, grafted area and unit metric. -/
def plumbingScalarNeckClosedForm (r₀ : ℝ) (h₁ : 4 * ‖τ.value‖ < r₀) (h₂ : r₀ < 1 / 4) :=
  neckClosedForm (plumbingScalarNeckCircle B τ S hcharts hfirst hsecond A r₀ h₁ h₂)
    (plumbingPartition B τ S hcharts hfirst hsecond A)
    (plumbingArea B τ S hcharts hfirst hsecond A)
    (plumbingUnitMetric B τ S hcharts hfirst hsecond A)

end ArithCoh.Jorgenson.Gluing.NeckTrace
