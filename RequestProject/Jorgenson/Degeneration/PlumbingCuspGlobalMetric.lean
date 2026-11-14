module
public import RequestProject.Jorgenson.Degeneration.PlumbingCuspExteriorTensor
public import RequestProject.Jorgenson.Degeneration.ConformalTensorReverse

/-! # The constructed global cusp-limit metric on the original punctured normalization -/
@[expose] public noncomputable section
open Set Topology
open scoped ContDiff
namespace ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.Conformal
variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X]

omit [IsManifold complexModel ∞ X] in
theorem cuspMetricChart_branch_disjoint (B : BaseCharts X) :
    Disjoint (cuspMetricChart B (Sum.inr false)).source
      (cuspMetricChart B (Sum.inr true)).source := by
  have hs : (cuspDisk.openPartialHomeomorphSubtypeCoe cuspDisk_nonempty).source = univ := rfl
  simpa only [cuspMetricChart, firstCuspLiftedChart, secondCuspLiftedChart,
    OpenPartialHomeomorph.lift_openEmbedding_source,
    hs, image_univ] using cusp_inclusions_disjoint B

theorem cuspMetricWeight_transform (B : BaseCharts X)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
    (A : AtlasMetric (baseMetricChart (X := X))) (i j : BaseMetricIndex X ⊕ Bool)
    {z : ℂ} (hz : z ∈ (transition (cuspMetricChart B) i j).source) :
    cuspMetricWeight B hfirst hsecond A i z =
      Complex.normSq (deriv (transition (cuspMetricChart B) i j) z) *
        cuspMetricWeight B hfirst hsecond A j (transition (cuspMetricChart B) i j z) := by
  let c := cuspMetricChart B
  let W := cuspMetricWeight B hfirst hsecond A
  have hself (k) {w : ℂ} (hw : w ∈ (transition c k k).source) :
      W k w = Complex.normSq (deriv (transition c k k) w) * W k (transition c k k w) := by
    rw [transition_deriv_self c k hw.1, Complex.normSq_one, one_mul]
    exact congrArg (W k) ((c k).right_inv hw.1).symm
  rcases i with i | b
  · rcases j with j | d
    · have hp := cusp_transition_original_point B hfirst hsecond _ _ hz
      rw [cusp_transition_original_deriv B hfirst hsecond _ _ hz, hp.2]
      exact A.transform i j z hp.1
    · cases d
      · exact cusp_exterior_first_tensor B hfirst hsecond A i hz
      · exact cusp_exterior_second_tensor B hfirst hsecond A i hz
  · rcases j with j | d
    · apply tensor_identity_reverse c (cuspMetricChart_holomorphic B hfirst hsecond A) W
        (Sum.inl j) (Sum.inr b) _ hz
      intro w hw
      cases b
      · exact cusp_exterior_first_tensor B hfirst hsecond A j hw
      · exact cusp_exterior_second_tensor B hfirst hsecond A j hw
    · cases b <;> cases d
      · exact hself _ hz
      · exact False.elim (Set.disjoint_left.mp (cuspMetricChart_branch_disjoint B)
          ((c (Sum.inr false)).map_target hz.1) hz.2)
      · exact False.elim (Set.disjoint_left.mp (cuspMetricChart_branch_disjoint B)
          hz.2 ((c (Sum.inr true)).map_target hz.1))
      · exact hself _ hz

/-- The original punctured normalization carries the actual glued smooth positive cusp metric. -/
def cuspGlobalMetric (B : BaseCharts X)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
    (A : AtlasMetric (baseMetricChart (X := X))) : AtlasMetric (cuspMetricChart B) where
  cover := cuspMetricChart_cover B A
  holomorphic := cuspMetricChart_holomorphic B hfirst hsecond A
  weight := cuspMetricWeight B hfirst hsecond A
  smooth := cuspMetricWeight_smooth B hfirst hsecond A
  positive := cuspMetricWeight_positive B hfirst hsecond A
  transform i j _ hz := cuspMetricWeight_transform B hfirst hsecond A i j hz

end ArithCoh.Jorgenson.Degeneration.Plumbing
