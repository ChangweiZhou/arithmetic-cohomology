module

public import RequestProject.Jorgenson.Degeneration.PlumbingCentralBranches

/-! # The normalization map to the actual global central fiber

The fixed base maps identically through the exterior and through the two
coordinate-axis branches on the marked disks. Their agreement is proved
using the actual quotient overlap, giving a continuous map from the fixed
normalization to the central fiber.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace

namespace ArithCoh.Jorgenson.Degeneration.Plumbing

variable {X : Type*} [TopologicalSpace X] [T2Space X]

omit [T2Space X] in
theorem deletedDisk_coordinate (e : OpenPartialHomeomorph X ℂ)
    (he : Metric.closedBall (0 : ℂ) 1 ⊆ e.target) {x : X} (hx : x ∈ deletedDisk e) :
    x ∈ e.source ∧ ‖e x‖ ≤ (1 / 4 : ℝ) := by
  obtain ⟨z, hz, rfl⟩ := hx
  have ht := quarter_disk_subset he hz
  refine ⟨e.map_target ht, ?_⟩
  rw [e.right_inv ht]
  simpa [Metric.mem_closedBall, dist_zero_right] using hz

omit [T2Space X] in
theorem deletedDisk_subset_coordinateDisk (e : OpenPartialHomeomorph X ℂ)
    (he : Metric.closedBall (0 : ℂ) 1 ⊆ e.target) : deletedDisk e ⊆ coordinateDisk e := by
  intro x hx
  have h := deletedDisk_coordinate e he hx
  exact ⟨h.1, by simpa [Metric.mem_ball, dist_zero_right] using (show ‖e x‖ < (1 : ℝ) by linarith [h.2])⟩

/-- The actual map from the fixed normalization to the global central fiber. -/
def centralNormalization (B : BaseCharts X) (x : X) : TotalFiber B nodeZero := by
  classical
  exact if he : x ∈ B.exterior then exteriorTotalFiberInclusion B nodeZero ⟨x, he⟩
    else if h1 : x ∈ deletedDisk B.first then
      centralFirstInclusion B ⟨x, deletedDisk_subset_coordinateDisk B.first B.first_disk h1⟩
    else centralSecondInclusion B ⟨x, deletedDisk_subset_coordinateDisk B.second B.second_disk
      (by by_contra h2; exact he (by exact not_or.mpr ⟨h1, h2⟩))⟩

theorem centralNormalization_exterior (B : BaseCharts X) (x : B.exterior) :
    centralNormalization B x = exteriorTotalFiberInclusion B nodeZero x := by
  simp only [centralNormalization, dif_pos x.property]

theorem centralNormalization_first (B : BaseCharts X) (x : coordinateDisk B.first) :
    centralNormalization B x = centralFirstInclusion B x := by
  classical
  by_cases he : (x : X) ∈ B.exterior
  · rw [centralNormalization_exterior B ⟨x, he⟩]
    exact centralExterior_first B x he
  · have h1 : (x : X) ∈ deletedDisk B.first := by
      by_contra h1
      have h2 : (x : X) ∈ deletedDisk B.second := by
        by_contra h2
        exact he (not_or.mpr ⟨h1, h2⟩)
      exact Set.disjoint_left.mp B.disjoint x.property.1
        (deletedDisk_subset_source B.second B.second_disk h2)
    simp only [centralNormalization, dif_neg he, dif_pos h1]

theorem centralNormalization_second (B : BaseCharts X) (x : coordinateDisk B.second) :
    centralNormalization B x = centralSecondInclusion B x := by
  classical
  by_cases he : (x : X) ∈ B.exterior
  · rw [centralNormalization_exterior B ⟨x, he⟩]
    exact centralExterior_second B x he
  · have h1 : (x : X) ∉ deletedDisk B.first := fun h =>
      Set.disjoint_left.mp B.disjoint (deletedDisk_subset_source B.first B.first_disk h) x.property.1
    simp only [centralNormalization, dif_neg he, dif_neg h1]

theorem normalization_disk_cover (B : BaseCharts X) :
    ((B.exterior : Set X) ∪ (coordinateDisk B.first : Set X)) ∪ coordinateDisk B.second = univ := by
  apply Set.eq_univ_of_forall
  intro x
  by_cases he : x ∈ B.exterior
  · exact Or.inl (Or.inl he)
  · have hd : x ∈ deletedDisk B.first ∪ deletedDisk B.second := not_not.mp he
    rcases hd with hd | hd
    · exact Or.inl (Or.inr (deletedDisk_subset_coordinateDisk B.first B.first_disk hd))
    · exact Or.inr (deletedDisk_subset_coordinateDisk B.second B.second_disk hd)

/-- Continuity is proved on the actual three-piece open cover. -/
theorem centralNormalization_continuous (B : BaseCharts X) : Continuous (centralNormalization B) := by
  have he : ContinuousOn (centralNormalization B) (B.exterior : Set X) := by
    rw [continuousOn_iff_continuous_restrict]
    exact (exteriorTotalFiber_openEmbedding B nodeZero).continuous.congr
      (fun x => (centralNormalization_exterior B x).symm)
  have h1 : ContinuousOn (centralNormalization B) (coordinateDisk B.first : Set X) := by
    rw [continuousOn_iff_continuous_restrict]
    exact (centralFirstInclusion_continuous B).congr (fun x => (centralNormalization_first B x).symm)
  have h2 : ContinuousOn (centralNormalization B) (coordinateDisk B.second : Set X) := by
    rw [continuousOn_iff_continuous_restrict]
    exact (centralSecondInclusion_continuous B).congr (fun x => (centralNormalization_second B x).symm)
  rw [← continuousOn_univ, ← normalization_disk_cover B]
  exact (he.union_of_isOpen h1 B.exterior.isOpen (coordinateDisk B.first).isOpen).union_of_isOpen h2
    (B.exterior.isOpen.union (coordinateDisk B.first).isOpen) (coordinateDisk B.second).isOpen

end ArithCoh.Jorgenson.Degeneration.Plumbing
