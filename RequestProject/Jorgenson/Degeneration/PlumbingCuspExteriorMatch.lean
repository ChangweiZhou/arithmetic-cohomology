module

public import RequestProject.Jorgenson.Degeneration.PlumbingPuncturedNormalization

/-! # Exact original-background tensor match for normalization cusp gluing -/

@[expose] public noncomputable section
open Set Topology TopologicalSpace
open scoped ContDiff
namespace ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.Conformal
variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- The actual cusp branches in the punctured normalization are disjoint. -/
theorem cusp_inclusions_disjoint (B : BaseCharts X) :
    Disjoint (range (firstCuspInclusion B)) (range (secondCuspInclusion B)) := by
  apply Set.disjoint_left.mpr
  rintro p ⟨z, rfl⟩ ⟨w, hw⟩
  have he : B.second.symm w = B.first.symm z := congrArg Subtype.val hw
  exact Set.disjoint_left.mp B.disjoint
    (B.first.map_target (cusp_coordinate_target B.first B.first_disk z))
    (he ▸ B.second.map_target (cusp_coordinate_target B.second B.second_disk w))

/-- On the actual first-cusp/exterior overlap the SAME density is the original background. -/
theorem firstCusp_exterior_density (B : BaseCharts X) (A : ℂ → ℝ)
    (x : B.metricExterior) (z : cuspDisk)
    (h : cuspExteriorInclusion B x = firstCuspInclusion B z) :
    graftedCuspDensity A z = A z := by
  have he : (x : X) = B.first.symm z := congrArg Subtype.val h
  have hx : (x : X) ∈ B.first.source := he ▸
    B.first.map_target (cusp_coordinate_target B.first B.first_disk z)
  have hn := metricExterior_first_norm B x hx
  have hc : B.first x = (z : ℂ) := by
    rw [he]
    exact B.first.right_inv (cusp_coordinate_target B.first B.first_disk z)
  rw [hc] at hn
  exact graftedCuspDensity_outer A hn.le

/-- On the actual second-cusp/exterior overlap the SAME density is the original background. -/
theorem secondCusp_exterior_density (B : BaseCharts X) (A : ℂ → ℝ)
    (x : B.metricExterior) (z : cuspDisk)
    (h : cuspExteriorInclusion B x = secondCuspInclusion B z) :
    graftedCuspDensity A z = A z := by
  have he : (x : X) = B.second.symm z := congrArg Subtype.val h
  have hx : (x : X) ∈ B.second.source := he ▸
    B.second.map_target (cusp_coordinate_target B.second B.second_disk z)
  have hn := metricExterior_second_norm B x hx
  have hc : B.second x = (z : ℂ) := by
    rw [he]
    exact B.second.right_inv (cusp_coordinate_target B.second B.second_disk z)
  rw [hc] at hn
  exact graftedCuspDensity_outer A hn.le

variable [ChartedSpace ℂ X]

/-- The actual original atlas tensor law supplies first-branch metric compatibility. -/
theorem firstCusp_original_tensor_match (B : BaseCharts X)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (A : AtlasMetric (baseMetricChart (X := X))) (i : BaseMetricIndex X)
    {z : ℂ} (hz : z ∈ (transition baseMetricChart i ⟨B.first,hfirst⟩).source)
    (hex : i.val.symm z ∈ B.metricExterior) :
    A.weight i z = Complex.normSq (deriv (transition baseMetricChart i ⟨B.first,hfirst⟩) z) *
      graftedCuspDensity (A.weight ⟨B.first,hfirst⟩)
        (transition baseMetricChart i ⟨B.first,hfirst⟩ z) := by
  have hn := metricExterior_first_norm B ⟨i.val.symm z, hex⟩ hz.2
  change (1 / 2 : ℝ) < ‖transition baseMetricChart i ⟨B.first,hfirst⟩ z‖ at hn
  rw [graftedCuspDensity_outer _ hn.le]
  exact A.transform i ⟨B.first,hfirst⟩ z hz

/-- The same original atlas tensor law supplies second-branch metric compatibility. -/
theorem secondCusp_original_tensor_match (B : BaseCharts X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
    (A : AtlasMetric (baseMetricChart (X := X))) (i : BaseMetricIndex X)
    {z : ℂ} (hz : z ∈ (transition baseMetricChart i ⟨B.second,hsecond⟩).source)
    (hex : i.val.symm z ∈ B.metricExterior) :
    A.weight i z = Complex.normSq (deriv (transition baseMetricChart i ⟨B.second,hsecond⟩) z) *
      graftedCuspDensity (A.weight ⟨B.second,hsecond⟩)
        (transition baseMetricChart i ⟨B.second,hsecond⟩ z) := by
  have hn := metricExterior_second_norm B ⟨i.val.symm z, hex⟩ hz.2
  change (1 / 2 : ℝ) < ‖transition baseMetricChart i ⟨B.second,hsecond⟩ z‖ at hn
  rw [graftedCuspDensity_outer _ hn.le]
  exact A.transform i ⟨B.second,hsecond⟩ z hz

end ArithCoh.Jorgenson.Degeneration.Plumbing
