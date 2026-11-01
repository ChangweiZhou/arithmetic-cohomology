module
public import RequestProject.Jorgenson.Degeneration.PlumbingCuspTransition

/-! # Tensor matching on the actual lifted exterior-to-cusp transitions -/
@[expose] public noncomputable section
open Set Topology
open scoped ContDiff
namespace ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.Conformal
variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]

theorem cusp_exterior_inverse_mem (B : BaseCharts X) (i : BaseMetricIndex X)
    {z : ℂ} (hz : z ∈ (cuspMetricChart B (Sum.inl i)).target) :
    i.val.symm z ∈ B.metricExterior := by
  have hp := (cuspMetricChart B (Sum.inl i)).map_target hz
  rw [cuspMetricChart, OpenPartialHomeomorph.lift_openEmbedding_source] at hp
  obtain ⟨x, hx, he⟩ := hp
  have hc := (cuspMetricChart B (Sum.inl i)).right_inv hz
  simp only [cuspMetricChart] at hc
  rw [← he] at hc
  change (i.val.subtypeRestr B.metricExterior_nonempty).lift_openEmbedding
    (cuspExterior_openEmbedding B) (cuspExteriorInclusion B x) = z at hc
  rw [OpenPartialHomeomorph.lift_openEmbedding_apply] at hc
  have hi : (x : X) ∈ i.val.source := by
    rwa [OpenPartialHomeomorph.subtypeRestr_source] at hx
  have hv : i.val.symm z = (x : X) := by
    rw [← hc]
    exact i.val.left_inv hi
  rw [hv]
  exact x.property


theorem cusp_exterior_first_tensor (B : BaseCharts X)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
    (A : AtlasMetric (baseMetricChart (X := X))) (i : BaseMetricIndex X)
    {z : ℂ} (hz : z ∈ (transition (cuspMetricChart B) (Sum.inl i) (Sum.inr false)).source) :
    cuspMetricWeight B hfirst hsecond A (Sum.inl i) z =
      Complex.normSq (deriv (transition (cuspMetricChart B) (Sum.inl i) (Sum.inr false)) z) *
        cuspMetricWeight B hfirst hsecond A (Sum.inr false)
          (transition (cuspMetricChart B) (Sum.inl i) (Sum.inr false) z) := by
  have hp := cusp_transition_original_point B hfirst hsecond _ _ hz
  rw [cusp_transition_original_deriv B hfirst hsecond _ _ hz, hp.2]
  exact firstCusp_original_tensor_match B hfirst A i hp.1 (cusp_exterior_inverse_mem B i hz.1)

theorem cusp_exterior_second_tensor (B : BaseCharts X)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
    (A : AtlasMetric (baseMetricChart (X := X))) (i : BaseMetricIndex X)
    {z : ℂ} (hz : z ∈ (transition (cuspMetricChart B) (Sum.inl i) (Sum.inr true)).source) :
    cuspMetricWeight B hfirst hsecond A (Sum.inl i) z =
      Complex.normSq (deriv (transition (cuspMetricChart B) (Sum.inl i) (Sum.inr true)) z) *
        cuspMetricWeight B hfirst hsecond A (Sum.inr true)
          (transition (cuspMetricChart B) (Sum.inl i) (Sum.inr true) z) := by
  have hp := cusp_transition_original_point B hfirst hsecond _ _ hz
  rw [cusp_transition_original_deriv B hfirst hsecond _ _ hz, hp.2]
  exact secondCusp_original_tensor_match B hsecond A i hp.1 (cusp_exterior_inverse_mem B i hz.1)

end ArithCoh.Jorgenson.Degeneration.Plumbing
