module
public import RequestProject.Jorgenson.Degeneration.PlumbingCuspGlobalArea
public import RequestProject.Jorgenson.Degeneration.ConformalAreaChartImage
public import RequestProject.Jorgenson.Degeneration.PlumbingCuspRadiusArea

/-! # Exact areas of actual cusp neighborhoods in the constructed limit surface -/
@[expose] public noncomputable section
open Set Topology TopologicalSpace MeasureTheory
open scoped ContDiff
namespace ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.Conformal
variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace ℂ X] [IsManifold complexModel ∞ X]
local instance : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact ℂ X
local instance (B : BaseCharts X) : MeasurableSpace B.puncturedNormalization := borel B.puncturedNormalization
local instance (B : BaseCharts X) : BorelSpace B.puncturedNormalization := ⟨rfl⟩
local instance (B : BaseCharts X) : Nonempty B.puncturedNormalization := puncturedNormalization_nonempty B

def cuspNeighborhood (B : BaseCharts X) (b : Bool) (r : ℝ) : Set B.puncturedNormalization :=
  (cuspMetricChart B (Sum.inr b)).symm '' {z : ℂ | z ≠ 0 ∧ ‖z‖ < r}

theorem cuspNeighborhood_area (B : BaseCharts X)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
    (A : AtlasMetric (baseMetricChart (X := X))) (b : Bool)
    {T : ℝ} (hT : 0 < T) (hr : Real.exp (-T) ≤ (1 / 4 : ℝ)) :
    cuspGlobalArea B hfirst hsecond A (cuspNeighborhood B b (Real.exp (-T))) =
      ENNReal.ofReal (2 * Real.pi / T) := by
  let s := {z : ℂ | z ≠ 0 ∧ ‖z‖ < Real.exp (-T)}
  have ho : IsOpen s := isOpen_compl_singleton.inter (isOpen_lt continuous_norm continuous_const)
  have hs : s ⊆ (cuspMetricChart B (Sum.inr b)).target := by
    intro z hz
    have hz1 : ‖z‖ < 1 := lt_of_lt_of_le hz.2 (hr.trans (by norm_num))
    cases b <;> simpa only [cuspMetricChart, firstCuspLiftedChart, secondCuspLiftedChart,
      OpenPartialHomeomorph.lift_openEmbedding_target, Opens.openPartialHomeomorphSubtypeCoe_target]
      using And.intro hz.1 hz1
  rw [cuspGlobalArea, cuspNeighborhood, AtlasMetric.area_chart_image _ _ s ho hs]
  calc
    _ = ∫⁻ z in s, ENNReal.ofReal (cuspDensity z) := by
      apply setLIntegral_congr_fun ho.measurableSet
      intro z hz
      have hi := graftedCuspDensity_inner (A.weight ⟨B.first,hfirst⟩) hz.1 (hz.2.le.trans hr)
      have hj := graftedCuspDensity_inner (A.weight ⟨B.second,hsecond⟩) hz.1 (hz.2.le.trans hr)
      cases b
      · exact congrArg ENNReal.ofReal hi
      · exact congrArg ENNReal.ofReal hj
    _ = _ := cuspRadiusArea_exp hT

/-- Quantitative native area comparison for the two developing cusps (one node). -/
theorem twoCusp_area_comparison (B : BaseCharts X)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
    (A : AtlasMetric (baseMetricChart (X := X)))
    {T : ℝ} (hT : 0 < T) (hpi : Real.pi ≤ T)
    (hr : Real.exp (-T) ≤ (1 / 4 : ℝ)) :
    cuspGlobalArea B hfirst hsecond A
      (cuspNeighborhood B false (Real.exp (-T)) ∪ cuspNeighborhood B true (Real.exp (-T))) ≤
        ENNReal.ofReal (2 - 2 * Real.pi / Real.log (Real.exp (-T))) := by
  have hv : 0 ≤ 2 * Real.pi / T := div_nonneg (by positivity) hT.le
  calc
    _ ≤ cuspGlobalArea B hfirst hsecond A (cuspNeighborhood B false (Real.exp (-T))) +
      cuspGlobalArea B hfirst hsecond A (cuspNeighborhood B true (Real.exp (-T))) := measure_union_le _ _
    _ = ENNReal.ofReal (4 * Real.pi / T) := by
      rw [cuspNeighborhood_area B hfirst hsecond A false hT hr,
        cuspNeighborhood_area B hfirst hsecond A true hT hr, ← ENNReal.ofReal_add hv hv]
      congr 1
      ring
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have hd : 2 * Real.pi / T ≤ 2 := (div_le_iff₀ hT).mpr (by nlinarith)
      rw [Real.log_exp, div_neg]
      have he : 4 * Real.pi / T = 2 * (2 * Real.pi / T) := by ring
      rw [he]
      linarith

end ArithCoh.Jorgenson.Degeneration.Plumbing
