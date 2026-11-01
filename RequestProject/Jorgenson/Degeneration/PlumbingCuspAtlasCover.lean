module
public import RequestProject.Jorgenson.Degeneration.PlumbingCuspAtlas

/-! # The constructed holomorphic cusp atlas covers the actual punctured normalization -/
@[expose] public noncomputable section
open Set Topology
namespace ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.Conformal
variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]

theorem cuspMetricChart_cover (B : BaseCharts X)
    (A : AtlasMetric (baseMetricChart (X := X))) (p : B.puncturedNormalization) :
    ∃ i, p ∈ (cuspMetricChart B i).source := by
  rcases puncturedNormalization_cover B p with ⟨x,rfl⟩ | ⟨z,rfl⟩ | ⟨z,rfl⟩
  · obtain ⟨i, hi⟩ := A.cover (x : X)
    refine ⟨Sum.inl i, ?_⟩
    rw [cuspMetricChart, OpenPartialHomeomorph.lift_openEmbedding_source]
    refine ⟨x, ?_, rfl⟩
    rw [OpenPartialHomeomorph.subtypeRestr_source]
    exact hi
  · refine ⟨Sum.inr false, ?_⟩
    rw [cuspMetricChart, firstCuspLiftedChart, OpenPartialHomeomorph.lift_openEmbedding_source]
    exact ⟨z, mem_univ _, rfl⟩
  · refine ⟨Sum.inr true, ?_⟩
    rw [cuspMetricChart, secondCuspLiftedChart, OpenPartialHomeomorph.lift_openEmbedding_source]
    exact ⟨z, mem_univ _, rfl⟩

end ArithCoh.Jorgenson.Degeneration.Plumbing
