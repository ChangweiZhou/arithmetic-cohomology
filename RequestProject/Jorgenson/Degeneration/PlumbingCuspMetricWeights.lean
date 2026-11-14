module
public import RequestProject.Jorgenson.Degeneration.PlumbingCuspAtlasCover

/-! # The actual global cusp metric's smooth positive chart weights -/
@[expose] public noncomputable section
open Set Topology
open scoped ContDiff
namespace ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.Conformal
variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X]

def cuspMetricWeight (B : BaseCharts X)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
    (A : AtlasMetric (baseMetricChart (X := X))) : (BaseMetricIndex X ⊕ Bool) → ℂ → ℝ
  | .inl i => A.weight i
  | .inr false => graftedCuspDensity (A.weight ⟨B.first,hfirst⟩)
  | .inr true => graftedCuspDensity (A.weight ⟨B.second,hsecond⟩)

theorem cuspMetricWeight_smooth (B : BaseCharts X)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
    (A : AtlasMetric (baseMetricChart (X := X))) (i : BaseMetricIndex X ⊕ Bool) :
    ContDiffOn ℝ ∞ (cuspMetricWeight B hfirst hsecond A i) (cuspMetricChart B i).target := by
  rcases i with i | b
  · exact (A.smooth i).mono (i.val.subtypeRestr_target_subset B.metricExterior_nonempty)
  · cases b
    · exact (branchCuspMetric ⟨B.first,hfirst⟩ B.first_disk A).smooth ()
    · exact (branchCuspMetric ⟨B.second,hsecond⟩ B.second_disk A).smooth ()

theorem cuspMetricWeight_positive (B : BaseCharts X)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
    (A : AtlasMetric (baseMetricChart (X := X))) (i : BaseMetricIndex X ⊕ Bool)
    (z : ℂ) (hz : z ∈ (cuspMetricChart B i).target) :
    0 < cuspMetricWeight B hfirst hsecond A i z := by
  rcases i with i | b
  · exact A.positive i z (i.val.subtypeRestr_target_subset B.metricExterior_nonempty hz)
  · cases b
    · exact (branchCuspMetric ⟨B.first,hfirst⟩ B.first_disk A).positive () z hz
    · exact (branchCuspMetric ⟨B.second,hsecond⟩ B.second_disk A).positive () z hz

end ArithCoh.Jorgenson.Degeneration.Plumbing
