module

public import RequestProject.Jorgenson.Degeneration.PlumbingTotalHausdorff

/-! # The actual two-dimensional atlas of the total plumbing space -/

@[expose] public noncomputable section

open Set Topology TopologicalSpace

namespace ArithCoh.Jorgenson.Degeneration.Plumbing

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]

def totalBaseChart (B : BaseCharts X) (c : OpenPartialHomeomorph X ℂ) :
    OpenPartialHomeomorph (B.exterior × nodeParameterDisk) (ℂ × ℂ) :=
  (c.subtypeRestr B.exterior_nonempty).prod
    (nodeParameterDisk.openPartialHomeomorphSubtypeCoe inferInstance)

def totalChart (B : BaseCharts X) : B.exterior ⊕ Unit → OpenPartialHomeomorph (TotalSpace B) (ℂ × ℂ)
  | .inl x => (totalBaseChart B (chartAt ℂ (x : X))).lift_openEmbedding (totalExterior_openEmbedding B)
  | .inr _ => (nodeTotalDomain.openPartialHomeomorphSubtypeCoe inferInstance).lift_openEmbedding
      (totalNeck_openEmbedding B)

theorem total_chart_cover (B : BaseCharts X) (p : TotalSpace B) :
    ∃ i, p ∈ (totalChart B i).source := by
  rcases totalCover B p with ⟨⟨x, q⟩, rfl⟩ | ⟨z, rfl⟩
  · refine ⟨Sum.inl x, ?_⟩
    rw [totalChart, OpenPartialHomeomorph.lift_openEmbedding_source]
    refine ⟨(x, q), ?_, rfl⟩
    change x ∈ ((chartAt ℂ (x : X)).subtypeRestr B.exterior_nonempty).source ∧ q ∈ univ
    rw [OpenPartialHomeomorph.subtypeRestr_source]
    exact ⟨mem_chart_source ℂ (x : X), mem_univ _⟩
  · refine ⟨Sum.inr (), ?_⟩
    rw [totalChart, OpenPartialHomeomorph.lift_openEmbedding_source]
    exact ⟨z, mem_univ _, rfl⟩

def totalChartedSpace (B : BaseCharts X) : ChartedSpace (ℂ × ℂ) (TotalSpace B) where
  atlas := range (totalChart B)
  chartAt p := totalChart B (total_chart_cover B p).choose
  mem_chart_source p := (total_chart_cover B p).choose_spec
  chart_mem_atlas _ := mem_range_self _

end ArithCoh.Jorgenson.Degeneration.Plumbing
