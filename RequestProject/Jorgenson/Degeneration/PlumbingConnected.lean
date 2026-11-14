module

public import RequestProject.Jorgenson.Degeneration.PlumbingExteriorConnected
public import Mathlib.Topology.Connected.LocPathConnected

/-! # Connectedness of the actual plumbing fibers

The exterior is connected by removing the fixed coordinate disks. The
annular neck is connected by its exponential covering. The actual two open
embeddings have a common point, so their covering union is connected.
-/

@[expose] public noncomputable section

open Set Topology

namespace ArithCoh.Jorgenson.Degeneration.Plumbing

variable {X : Type*} [TopologicalSpace X] [T2Space X]

instance neckConnected (τ : Parameter) : ConnectedSpace τ.neck := by
  apply isConnected_iff_connectedSpace.mp
  exact ⟨nonempty_subtype.mp τ.neck_nonempty,
    complex_annulus_isPreconnected (norm_pos_iff.mpr τ.nonzero) (by norm_num : (0 : ℝ) < 1)⟩

theorem fiber_ranges_inter_nonempty (B : BaseCharts X) (τ : Parameter) :
    (range (exteriorInclusion B τ) ∩ range (neckInclusion B τ)).Nonempty := by
  have ht : (1 / 2 : ℂ) ∈ B.first.target := by
    apply B.first_disk
    norm_num [Metric.mem_closedBall, dist_zero_right]
  have hs := B.first.map_target ht
  have he : B.first (B.first.symm (1 / 2)) = (1 / 2 : ℂ) := B.first.right_inv ht
  have hx : B.first.symm (1 / 2) ∈ B.exterior :=
    B.first_outer_mem_exterior hs (by rw [he]; norm_num)
  let x : B.exterior := ⟨B.first.symm (1 / 2), hx⟩
  have hb : x ∈ (firstBranch B τ).source :=
    firstBranch_mem_source B τ x hs (by change ‖B.first (B.first.symm (1 / 2))‖ < 1; rw [he]; norm_num)
  exact ⟨exteriorInclusion B τ x, ⟨x, rfl⟩,
    ⟨firstBranch B τ x, (glue_first B τ x hb).symm⟩⟩

theorem fiber_ranges_cover (B : BaseCharts X) (τ : Parameter) :
    range (exteriorInclusion B τ) ∪ range (neckInclusion B τ) = univ := by
  exact Set.eq_univ_of_forall (fiber_cover B τ)

instance fiberConnected (B : BaseCharts X) (τ : Parameter) [PreconnectedSpace X] :
    ConnectedSpace (Fiber B τ) := by
  rw [connectedSpace_iff_univ, ← fiber_ranges_cover B τ]
  exact (isConnected_range (exterior_openEmbedding B τ).continuous).union
    (fiber_ranges_inter_nonempty B τ) (isConnected_range (neck_openEmbedding B τ).continuous)

/-- The constructed connected complex-topological surface is also path
connected, using its actual charted-space structure. -/
theorem fiber_pathConnected (B : BaseCharts X) (τ : Parameter) [PreconnectedSpace X] [ChartedSpace ℂ X] :
    PathConnectedSpace (Fiber B τ) := by
  letI := fiberChartedSpace B τ
  letI := ChartedSpace.locPathConnectedSpace ℂ (Fiber B τ)
  exact PathConnectedSpace.of_locPathConnectedSpace

end ArithCoh.Jorgenson.Degeneration.Plumbing
