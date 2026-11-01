module

public import RequestProject.Jorgenson.Degeneration.ComplexAnnulusConnected
public import RequestProject.Jorgenson.Degeneration.OpenAttachmentConnected

/-! # Connectedness of the fixed plumbing exterior

The two removed closed quarter-disks are filled back by open half-disks.
Their overlaps with the exterior are actual connected complex annuli, and
the half-disks are disjoint. Removing these attachments from a connected
base proves connectedness of the exterior without an extra hypothesis.
-/

@[expose] public noncomputable section

open Set Topology

namespace ArithCoh.Jorgenson.Degeneration.Plumbing

variable {X : Type*} [TopologicalSpace X] [T2Space X]

def chartHalfDisk (e : OpenPartialHomeomorph X ℂ) : Set X :=
  e.source ∩ e ⁻¹' Metric.ball 0 (1 / 2)

omit [T2Space X] in
theorem chartHalfDisk_isOpen (e : OpenPartialHomeomorph X ℂ) : IsOpen (chartHalfDisk e) :=
  e.isOpen_inter_preimage Metric.isOpen_ball

omit [T2Space X] in
theorem deletedDisk_subset_half (e : OpenPartialHomeomorph X ℂ)
    (he : Metric.closedBall (0 : ℂ) 1 ⊆ e.target) : deletedDisk e ⊆ chartHalfDisk e := by
  rintro x ⟨z, hz, rfl⟩
  have ht := quarter_disk_subset he hz
  refine ⟨e.map_target ht, ?_⟩
  change e (e.symm z) ∈ Metric.ball 0 (1 / 2)
  rw [e.right_inv ht]
  have hn : ‖z‖ ≤ (1 / 4 : ℝ) := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  simpa [Metric.mem_ball, dist_zero_right] using (show ‖z‖ < (1 / 2 : ℝ) by linarith)

def BaseCharts.swapCharts (B : BaseCharts X) : BaseCharts X where
  first := B.second
  second := B.first
  first_disk := B.second_disk
  second_disk := B.first_disk
  disjoint := B.disjoint.symm

theorem BaseCharts.swapCharts_exterior (B : BaseCharts X) :
    B.swapCharts.exterior = B.exterior := by
  apply SetLike.coe_injective
  simp only [BaseCharts.exterior, BaseCharts.swapCharts, union_comm]

theorem first_annulus_image (B : BaseCharts X) :
    B.first.symm '' {z : ℂ | (1 / 4 : ℝ) < ‖z‖ ∧ ‖z‖ < (1 / 2 : ℝ)} =
      (B.exterior : Set X) ∩ chartHalfDisk B.first := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    have ht : z ∈ B.first.target := B.first_disk (by
      simpa [Metric.mem_closedBall, dist_zero_right] using (show ‖z‖ ≤ (1 : ℝ) by linarith [hz.2]))
    have hs := B.first.map_target ht
    have hv := B.first.right_inv ht
    refine ⟨B.first_outer_mem_exterior hs (by rw [hv]; exact hz.1), hs, ?_⟩
    change B.first (B.first.symm z) ∈ Metric.ball 0 (1 / 2)
    rw [hv]
    simpa [Metric.mem_ball, dist_zero_right] using hz.2
  · rintro ⟨he, hs, hr⟩
    refine ⟨B.first x, ⟨B.exterior_norm_first ⟨x, he⟩ hs, ?_⟩, B.first.left_inv hs⟩
    simpa [Metric.mem_ball, dist_zero_right] using hr

theorem first_overlap_isPreconnected (B : BaseCharts X) :
    IsPreconnected ((B.exterior : Set X) ∩ chartHalfDisk B.first) := by
  rw [← first_annulus_image]
  apply (complex_annulus_isPreconnected (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num : (0 : ℝ) < 1 / 2)).image
  apply B.first.continuousOn_symm.mono
  intro z hz
  apply B.first_disk
  simpa [Metric.mem_closedBall, dist_zero_right] using (show ‖z‖ ≤ (1 : ℝ) by linarith [hz.2])

theorem second_overlap_isPreconnected (B : BaseCharts X) :
    IsPreconnected ((B.exterior : Set X) ∩ chartHalfDisk B.second) := by
  have h := first_overlap_isPreconnected B.swapCharts
  rw [BaseCharts.swapCharts_exterior] at h
  exact h

omit [T2Space X] in
theorem chartHalfDisks_disjoint (B : BaseCharts X) :
    Disjoint (chartHalfDisk B.first) (chartHalfDisk B.second) :=
  B.disjoint.mono inter_subset_left inter_subset_left

theorem exterior_halfDisk_cover (B : BaseCharts X) :
    ((B.exterior : Set X) ∪ chartHalfDisk B.first) ∪ chartHalfDisk B.second = univ := by
  apply Set.eq_univ_of_forall
  intro x
  by_cases hx : x ∈ B.exterior
  · exact Or.inl (Or.inl hx)
  · change ¬¬(x ∈ deletedDisk B.first ∨ x ∈ deletedDisk B.second) at hx
    rcases not_not.mp hx with h | h
    · exact Or.inl (Or.inr (deletedDisk_subset_half B.first B.first_disk h))
    · exact Or.inr (deletedDisk_subset_half B.second B.second_disk h)

/-- A connected fixed normalization has connected plumbing exterior. -/
theorem exterior_isPreconnected (B : BaseCharts X) [PreconnectedSpace X] :
    IsPreconnected (B.exterior : Set X) := by
  have hinter : ((B.exterior : Set X) ∪ chartHalfDisk B.first) ∩ chartHalfDisk B.second =
      (B.exterior : Set X) ∩ chartHalfDisk B.second := by
    rw [union_inter_distrib_right, (chartHalfDisks_disjoint B).inter_eq, union_empty]
  have hfirst : IsPreconnected ((B.exterior : Set X) ∪ chartHalfDisk B.first) :=
    isPreconnected_of_open_attachment (B.exterior.isOpen.union (chartHalfDisk_isOpen B.first))
      (chartHalfDisk_isOpen B.second) (hinter ▸ second_overlap_isPreconnected B)
      (by rw [exterior_halfDisk_cover]; exact isPreconnected_univ)
  exact isPreconnected_of_open_attachment B.exterior.isOpen (chartHalfDisk_isOpen B.first)
    (first_overlap_isPreconnected B) hfirst

instance exteriorConnected (B : BaseCharts X) [PreconnectedSpace X] : ConnectedSpace B.exterior := by
  letI := B.exterior_nonempty
  exact (isConnected_iff_connectedSpace).mp ⟨nonempty_subtype.mp B.exterior_nonempty, exterior_isPreconnected B⟩

end ArithCoh.Jorgenson.Degeneration.Plumbing
