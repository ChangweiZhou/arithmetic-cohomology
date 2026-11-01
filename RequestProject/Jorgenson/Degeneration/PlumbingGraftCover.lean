module

public import RequestProject.Jorgenson.Degeneration.PlumbingHolomorphic
public import RequestProject.Jorgenson.Degeneration.PlumbingCompactness

/-! # A smaller open exterior for gluing the grafted metric

The carrier `Plumbing.Fiber` is unchanged. The smaller exterior removes closed
half-disks; together with the same neck it still covers that carrier. Their
overlap lies outside radius 1/2 in the appropriate branch coordinate, exactly
where the annular graft is the fixed background metric.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace

namespace ArithCoh.Jorgenson.Degeneration.Plumbing

variable {X : Type*} [TopologicalSpace X] [T2Space X]

def halfDeletedDisk (e : OpenPartialHomeomorph X ℂ) : Set X :=
  e.symm '' Metric.closedBall (0 : ℂ) (1 / 2)

omit [T2Space X] in
theorem half_disk_subset {e : OpenPartialHomeomorph X ℂ}
    (he : Metric.closedBall (0 : ℂ) 1 ⊆ e.target) :
    Metric.closedBall (0 : ℂ) (1 / 2) ⊆ e.target :=
  (Metric.closedBall_subset_closedBall (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans he

omit [T2Space X] in
theorem halfDeletedDisk_compact (e : OpenPartialHomeomorph X ℂ)
    (he : Metric.closedBall (0 : ℂ) 1 ⊆ e.target) : IsCompact (halfDeletedDisk e) :=
  (isCompact_closedBall (0 : ℂ) (1 / 2)).image_of_continuousOn
    (e.continuousOn_symm.mono (half_disk_subset he))

def BaseCharts.metricExterior (B : BaseCharts X) : Opens X :=
  ⟨(halfDeletedDisk B.first ∪ halfDeletedDisk B.second)ᶜ,
    ((halfDeletedDisk_compact B.first B.first_disk).isClosed.union
      (halfDeletedDisk_compact B.second B.second_disk).isClosed).isOpen_compl⟩

theorem metricExterior_subset (B : BaseCharts X) : (B.metricExterior : Set X) ⊆ B.exterior := by
  intro x hx
  rintro (⟨z, hz, heq⟩ | ⟨z, hz, heq⟩)
  · exact hx (Or.inl ⟨z, Metric.closedBall_subset_closedBall (by norm_num) hz, heq⟩)
  · exact hx (Or.inr ⟨z, Metric.closedBall_subset_closedBall (by norm_num) hz, heq⟩)

def metricExteriorToExterior (B : BaseCharts X) : B.metricExterior → B.exterior :=
  Set.inclusion (metricExterior_subset B)

theorem metricExteriorToExterior_openEmbedding (B : BaseCharts X) :
    IsOpenEmbedding (metricExteriorToExterior B) :=
  .inclusion (metricExterior_subset B) (B.metricExterior.isOpen.preimage continuous_subtype_val)

def metricExteriorInclusion (B : BaseCharts X) (τ : Parameter) : B.metricExterior → Fiber B τ :=
  exteriorInclusion B τ ∘ metricExteriorToExterior B

theorem metricExterior_openEmbedding (B : BaseCharts X) (τ : Parameter) :
    IsOpenEmbedding (metricExteriorInclusion B τ) :=
  (exterior_openEmbedding B τ).comp (metricExteriorToExterior_openEmbedding B)

theorem metricExterior_first_norm (B : BaseCharts X) (x : B.metricExterior)
    (hx : (x : X) ∈ B.first.source) : (1 / 2 : ℝ) < ‖B.first x‖ := by
  by_contra h
  apply x.2
  exact Or.inl ⟨B.first x, by simpa [Metric.mem_closedBall, dist_zero_right] using le_of_not_gt h,
    B.first.left_inv hx⟩

theorem metricExterior_second_norm (B : BaseCharts X) (x : B.metricExterior)
    (hx : (x : X) ∈ B.second.source) : (1 / 2 : ℝ) < ‖B.second x‖ := by
  by_contra h
  apply x.2
  exact Or.inr ⟨B.second x, by simpa [Metric.mem_closedBall, dist_zero_right] using le_of_not_gt h,
    B.second.left_inv hx⟩

/-- The smaller exterior and the original neck still cover the same fiber. -/
theorem metric_cover (B : BaseCharts X) (τ : Parameter) (p : Fiber B τ) :
    (∃ x, metricExteriorInclusion B τ x = p) ∨ ∃ z, neckInclusion B τ z = p := by
  classical
  rcases fiber_cover B τ p with ⟨x, rfl⟩ | ⟨z, rfl⟩
  · by_cases hx : (x : X) ∈ B.metricExterior
    · exact Or.inl ⟨⟨x, hx⟩, rfl⟩
    · have hu : (x : X) ∈ halfDeletedDisk B.first ∪ halfDeletedDisk B.second := not_not.mp hx
      rcases hu with ⟨w, hw, heq⟩ | ⟨w, hw, heq⟩
      · have hn : ‖w‖ ≤ (1 / 2 : ℝ) := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
        have ht := half_disk_subset B.first_disk hw
        have hs : (x : X) ∈ B.first.source := heq ▸ B.first.map_target ht
        have he : B.first x = w := by rw [← heq, B.first.right_inv ht]
        have hb := firstBranch_mem_source B τ x hs (by rw [he]; linarith)
        exact Or.inr ⟨firstBranch B τ x, (glue_first B τ x hb).symm⟩
      · have hn : ‖w‖ ≤ (1 / 2 : ℝ) := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
        have ht := half_disk_subset B.second_disk hw
        have hs : (x : X) ∈ B.second.source := heq ▸ B.second.map_target ht
        have he : B.second x = w := by rw [← heq, B.second.right_inv ht]
        have hb := secondBranch_mem_source B τ x hs (by rw [he]; linarith)
        exact Or.inr ⟨secondBranch B τ x, (glue_second B τ x hb).symm⟩
  · exact Or.inr ⟨z, rfl⟩

end ArithCoh.Jorgenson.Degeneration.Plumbing
