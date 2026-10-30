module
public import RequestProject.Jorgenson.Degeneration.ConformalAreaRechart
public import RequestProject.Jorgenson.Degeneration.ConformalAreaIntegrals
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinAtlasMetric
public import RequestProject.Jorgenson.Degeneration.PlumbingGlobalArea

/-! The intrinsic spin atlas uses EXACTLY the original native grafted area.
Every native spin-chart integral is the actual grafted metric density integral;
the equality is constructed, not a metric or measure comparison input. -/
@[expose] public noncomputable section
open Set Topology MeasureTheory
open scoped ENNReal
open scoped ContDiff
namespace ArithCoh.Jorgenson.Degeneration.Plumbing
open Conformal Differentials
variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace ℂ X] [IsManifold complexModel ∞ X]
local instance (B : BaseCharts X) (τ : Parameter) : MeasurableSpace (Fiber B τ) := borel (Fiber B τ)
local instance (B : BaseCharts X) (τ : Parameter) : BorelSpace (Fiber B τ) := ⟨rfl⟩
local instance (B : BaseCharts X) (τ : Parameter) : SecondCountableTopology (Fiber B τ) :=
  fiberSecondCountable B τ
local instance (B : BaseCharts X) (τ : Parameter) : Nonempty (Fiber B τ) :=
  ⟨neckInclusion B τ τ.neck_nonempty.some⟩
variable (B : BaseCharts X) (τ : Parameter) (S : ArithCoh.Jorgenson.Surface.FiniteHolAtlas X)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
  (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))

def plumbingSpinNativeArea : Measure (Fiber B τ) :=
  (plumbingSpinAtlasMetric B τ S hcharts hfirst hsecond A).area

theorem plumbingSpinNativeArea_eq_graftedArea :
    plumbingSpinNativeArea B τ S hcharts hfirst hsecond A = graftedArea B τ hfirst hsecond A :=
  (graftedMetric B τ hfirst hsecond A).rechart_area (differentialChart B τ S)
    (plumbing_metric_spin_mixed_holomorphic B τ S hcharts hfirst hsecond)
    (plumbingDifferentialAtlas B τ S hcharts hfirst hsecond).cover

theorem graftedArea_spin_lintegral_chart (i : S.ι ⊕ Unit) (f : Fiber B τ → ℝ≥0∞)
    (hf : Measurable f) :
    ∫⁻ p in (differentialChart B τ S i).source, f p ∂graftedArea B τ hfirst hsecond A =
      ∫⁻ z in (differentialChart B τ S i).target,
        ENNReal.ofReal ((plumbingSpinAtlasMetric B τ S hcharts hfirst hsecond A).weight i z) *
          f ((differentialChart B τ S i).symm z) := by
  rw [← plumbingSpinNativeArea_eq_graftedArea B τ S hcharts hfirst hsecond A]
  exact (plumbingSpinAtlasMetric B τ S hcharts hfirst hsecond A).area_lintegral_chart i f hf

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem graftedArea_spin_integral_chart (i : S.ι ⊕ Unit) (f : Fiber B τ → F)
    (hf : StronglyMeasurable f) :
    ∫ p in (differentialChart B τ S i).source, f p ∂graftedArea B τ hfirst hsecond A =
      ∫ z in (differentialChart B τ S i).target,
        (plumbingSpinAtlasMetric B τ S hcharts hfirst hsecond A).weight i z •
          f ((differentialChart B τ S i).symm z) := by
  rw [← plumbingSpinNativeArea_eq_graftedArea B τ S hcharts hfirst hsecond A]
  exact (plumbingSpinAtlasMetric B τ S hcharts hfirst hsecond A).area_integral_chart i f hf

theorem graftedArea_spin_integral_supported (i : S.ι ⊕ Unit) (f : Fiber B τ → F)
    (hf : StronglyMeasurable f) (hsupport : Function.support f ⊆ (differentialChart B τ S i).source) :
    ∫ p, f p ∂graftedArea B τ hfirst hsecond A =
      ∫ z in (differentialChart B τ S i).target,
        (plumbingSpinAtlasMetric B τ S hcharts hfirst hsecond A).weight i z •
          f ((differentialChart B τ S i).symm z) := by
  rw [← plumbingSpinNativeArea_eq_graftedArea B τ S hcharts hfirst hsecond A]
  exact (plumbingSpinAtlasMetric B τ S hcharts hfirst hsecond A).area_integral_supported i f hf hsupport

end ArithCoh.Jorgenson.Degeneration.Plumbing
