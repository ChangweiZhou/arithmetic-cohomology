module

public import RequestProject.Jorgenson.Degeneration.PlumbingCuspAdaptedFamily
public import RequestProject.Jorgenson.Degeneration.PlumbingCuspArea
public import Mathlib.MeasureTheory.Measure.WithDensity

/-! # Actual conformal area measures of the limiting cusp charts

The measures use the original complex-coordinate density against Euclidean
area. Domination is a measure inequality on every measurable or arbitrary
subset, rather than a conditional real integral comparison.
-/

@[expose] public noncomputable section
open Set Topology Filter MeasureTheory
open scoped ContDiff
namespace ArithCoh.Jorgenson.Degeneration.Plumbing

/-- The fixed cusp half-disk in the original complex coordinate. -/
def cuspHalfDisk : Set ℂ := {z | z ≠ 0 ∧ ‖z‖ ≤ 1 / 2}

/-- The coordinate area measure of a conformal metric, restricted to the cusp half-disk. -/
def cuspChartArea (ρ : ℂ → ℝ) : Measure ℂ :=
  (volume.restrict cuspHalfDisk).withDensity (fun z => ENNReal.ofReal (ρ z))

/-- Pointwise density domination gives domination of the actual coordinate area measures. -/
theorem cuspChartArea_mono (ρ σ : ℂ → ℝ)
    (h : ∀ z ∈ cuspHalfDisk, ρ z ≤ σ z) : cuspChartArea ρ ≤ cuspChartArea σ := by
  apply withDensity_mono
  filter_upwards [ae_restrict_mem (by
    exact isClosed_singleton.measurableSet.compl.inter
      (isClosed_le continuous_norm continuous_const).measurableSet)] with z hz
  exact ENNReal.ofReal_le_ofReal (h z hz)

/-- The genuine grafted limit area is bounded by the hyperbolic cusp area measure. -/
theorem graftedCuspChartArea_le (A : ℂ → ℝ)
    (hA : ∀ z ∈ graftTransitionAnnulus, A z ≤ cuspDensity z) :
    cuspChartArea (graftedCuspDensity A) ≤ cuspChartArea cuspDensity := by
  apply cuspChartArea_mono
  intro z hz
  exact graftedCuspDensity_le_of_transition A hA hz.1 hz.2

open ArithCoh.Jorgenson.Degeneration.Conformal

/-- The area bound is produced for the SAME globally rescaled original metric on both branches. -/
theorem cuspAdaptedBackground_area_measure_bounds
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold complexModel ∞ X] (B : BaseCharts X)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
    (A : AtlasMetric (baseMetricChart (X := X))) :
    cuspChartArea (graftedCuspDensity
      ((cuspAdaptedBackground B hfirst hsecond A).weight ⟨B.first, hfirst⟩)) ≤
        cuspChartArea cuspDensity ∧
    cuspChartArea (graftedCuspDensity
      ((cuspAdaptedBackground B hfirst hsecond A).weight ⟨B.second, hsecond⟩)) ≤
        cuspChartArea cuspDensity := by
  exact ⟨graftedCuspChartArea_le _ (cuspAdaptedBackground_first_bound B hfirst hsecond A),
    graftedCuspChartArea_le _ (cuspAdaptedBackground_second_bound B hfirst hsecond A)⟩

end ArithCoh.Jorgenson.Degeneration.Plumbing
