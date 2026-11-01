module

public import RequestProject.Jorgenson.Degeneration.PlumbingNodeCoordinates

/-! # The open overlap for the total plumbing space

Both branch maps depend on the complex smoothing parameter including zero.
Their source and target pieces are proved disjoint, so they combine into
one actual open partial homeomorphism for quotient gluing.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace

namespace ArithCoh.Jorgenson.Degeneration.Plumbing

instance nodeParameterDisk_nonempty : Nonempty nodeParameterDisk := ⟨nodeZero⟩

instance nodeTotalDomain_nonempty : Nonempty nodeTotalDomain :=
  ⟨⟨(0, 0), by norm_num [nodeTotalDomain]⟩⟩

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- First sewing map from the fixed exterior times the parameter disk. -/
def totalFirstBranch (B : BaseCharts X) :
    OpenPartialHomeomorph (B.exterior × nodeParameterDisk) nodeTotalDomain :=
  (((cappedChart B.first).subtypeRestr B.exterior_nonempty).prod
    (nodeParameterDisk.openPartialHomeomorphSubtypeCoe inferInstance)).trans
      (nodeFirstCoordinate.trans (nodeTotalDomain.openPartialHomeomorphSubtypeCoe inferInstance).symm)

/-- Second sewing map uses the opposite coordinate on the same local total space. -/
def totalSecondBranch (B : BaseCharts X) :
    OpenPartialHomeomorph (B.exterior × nodeParameterDisk) nodeTotalDomain :=
  (((cappedChart B.second).subtypeRestr B.exterior_nonempty).prod
    (nodeParameterDisk.openPartialHomeomorphSubtypeCoe inferInstance)).trans
      (nodeSecondCoordinate.trans (nodeTotalDomain.openPartialHomeomorphSubtypeCoe inferInstance).symm)

theorem totalFirstBranch_source (B : BaseCharts X) (x : B.exterior × nodeParameterDisk)
    (hx : x ∈ (totalFirstBranch B).source) :
    (x.1 : X) ∈ B.first.source ∧ ‖B.first x.1‖ < 1 := by
  have h := hx.1.1
  simp only [OpenPartialHomeomorph.subtypeRestr_source, cappedChart,
    OpenPartialHomeomorph.restrOpen_source, Set.mem_preimage] at h
  exact ⟨h.1, by simpa [Metric.mem_ball, dist_zero_right] using h.2.2⟩

theorem totalSecondBranch_source (B : BaseCharts X) (x : B.exterior × nodeParameterDisk)
    (hx : x ∈ (totalSecondBranch B).source) :
    (x.1 : X) ∈ B.second.source ∧ ‖B.second x.1‖ < 1 := by
  have h := hx.1.1
  simp only [OpenPartialHomeomorph.subtypeRestr_source, cappedChart,
    OpenPartialHomeomorph.restrOpen_source, Set.mem_preimage] at h
  exact ⟨h.1, by simpa [Metric.mem_ball, dist_zero_right] using h.2.2⟩

theorem totalFirstBranch_apply (B : BaseCharts X) (x : B.exterior × nodeParameterDisk)
    (hx : x ∈ (totalFirstBranch B).source) :
    (totalFirstBranch B x).val = (B.first x.1, (x.2 : ℂ) / B.first x.1) := by
  exact (nodeTotalDomain.openPartialHomeomorphSubtypeCoe inferInstance).right_inv hx.2.2

theorem totalSecondBranch_apply (B : BaseCharts X) (x : B.exterior × nodeParameterDisk)
    (hx : x ∈ (totalSecondBranch B).source) :
    (totalSecondBranch B x).val = ((x.2 : ℂ) / B.second x.1, B.second x.1) := by
  exact (nodeTotalDomain.openPartialHomeomorphSubtypeCoe inferInstance).right_inv hx.2.2

theorem total_branch_sources_disjoint (B : BaseCharts X) :
    Disjoint (totalFirstBranch B).source (totalSecondBranch B).source := by
  rw [Set.disjoint_left]
  intro x hx hy
  exact Set.disjoint_left.mp B.disjoint (totalFirstBranch_source B x hx).1
    (totalSecondBranch_source B x hy).1

theorem totalFirstBranch_target_norm (B : BaseCharts X) (p : nodeTotalDomain)
    (hp : p ∈ (totalFirstBranch B).target) : (1 / 4 : ℝ) < ‖p.val.1‖ := by
  obtain ⟨x, hx, rfl⟩ := (totalFirstBranch B).image_source_eq_target.symm ▸ hp
  rw [totalFirstBranch_apply B x hx]
  exact B.exterior_norm_first x.1 (totalFirstBranch_source B x hx).1

theorem totalSecondBranch_target_norm (B : BaseCharts X) (p : nodeTotalDomain)
    (hp : p ∈ (totalSecondBranch B).target) : (1 / 4 : ℝ) < ‖p.val.2‖ := by
  obtain ⟨x, hx, rfl⟩ := (totalSecondBranch B).image_source_eq_target.symm ▸ hp
  rw [totalSecondBranch_apply B x hx]
  exact B.exterior_norm_second x.1 (totalSecondBranch_source B x hx).1

theorem total_branch_targets_disjoint (B : BaseCharts X) :
    Disjoint (totalFirstBranch B).target (totalSecondBranch B).target := by
  rw [Set.disjoint_left]
  intro p hp hq
  have h1 := totalFirstBranch_target_norm B p hp
  have h2 := totalSecondBranch_target_norm B p hq
  have hsmall := p.property.2.2
  rw [norm_mul] at hsmall
  nlinarith

theorem totalFirstBranch_mem_source (B : BaseCharts X) (x : B.exterior × nodeParameterDisk)
    (hx : (x.1 : X) ∈ B.first.source) (hr : ‖B.first x.1‖ < 1) :
    x ∈ (totalFirstBranch B).source := by
  have hcap : x.1 ∈ ((cappedChart B.first).subtypeRestr B.exterior_nonempty).source := by
    simp only [OpenPartialHomeomorph.subtypeRestr_source, cappedChart,
      OpenPartialHomeomorph.restrOpen_source, Set.mem_preimage, Set.mem_inter_iff]
    exact ⟨hx, hx, by simpa [Metric.mem_ball, dist_zero_right] using hr⟩
  have hf := B.exterior_norm_first x.1 hx
  have hz : B.first x.1 ≠ 0 := norm_pos_iff.mp (by linarith)
  have hq : ‖(x.2 : ℂ)‖ < (1 / 16 : ℝ) := by
    simpa [nodeParameterDisk, Metric.mem_ball, dist_zero_right] using x.2.property
  rw [totalFirstBranch, OpenPartialHomeomorph.trans_source]
  refine ⟨⟨hcap, mem_univ _⟩, ?_⟩
  change (B.first x.1, (x.2 : ℂ)) ∈
    (nodeFirstCoordinate.trans (nodeTotalDomain.openPartialHomeomorphSubtypeCoe inferInstance).symm).source
  refine ⟨hz, ?_⟩
  simp only [OpenPartialHomeomorph.symm_source, Opens.openPartialHomeomorphSubtypeCoe_target]
  change ‖B.first x.1‖ < 1 ∧ ‖(x.2 : ℂ) / B.first x.1‖ < 1 ∧
    ‖B.first x.1 * ((x.2 : ℂ) / B.first x.1)‖ < 1 / 16
  refine ⟨hr, ?_, ?_⟩
  · rw [norm_div]
    apply (div_lt_one (by linarith : 0 < ‖B.first x.1‖)).mpr
    linarith
  · have he : B.first x.1 * ((x.2 : ℂ) / B.first x.1) = (x.2 : ℂ) := by field_simp
    rwa [he]

theorem totalSecondBranch_mem_source (B : BaseCharts X) (x : B.exterior × nodeParameterDisk)
    (hx : (x.1 : X) ∈ B.second.source) (hr : ‖B.second x.1‖ < 1) :
    x ∈ (totalSecondBranch B).source := by
  have hcap : x.1 ∈ ((cappedChart B.second).subtypeRestr B.exterior_nonempty).source := by
    simp only [OpenPartialHomeomorph.subtypeRestr_source, cappedChart,
      OpenPartialHomeomorph.restrOpen_source, Set.mem_preimage, Set.mem_inter_iff]
    exact ⟨hx, hx, by simpa [Metric.mem_ball, dist_zero_right] using hr⟩
  have hf := B.exterior_norm_second x.1 hx
  have hz : B.second x.1 ≠ 0 := norm_pos_iff.mp (by linarith)
  have hq : ‖(x.2 : ℂ)‖ < (1 / 16 : ℝ) := by
    simpa [nodeParameterDisk, Metric.mem_ball, dist_zero_right] using x.2.property
  rw [totalSecondBranch, OpenPartialHomeomorph.trans_source]
  refine ⟨⟨hcap, mem_univ _⟩, ?_⟩
  change (B.second x.1, (x.2 : ℂ)) ∈
    (nodeSecondCoordinate.trans (nodeTotalDomain.openPartialHomeomorphSubtypeCoe inferInstance).symm).source
  refine ⟨⟨hz, mem_univ _⟩, ?_⟩
  simp only [OpenPartialHomeomorph.symm_source, Opens.openPartialHomeomorphSubtypeCoe_target]
  change ‖(x.2 : ℂ) / B.second x.1‖ < 1 ∧ ‖B.second x.1‖ < 1 ∧
    ‖((x.2 : ℂ) / B.second x.1) * B.second x.1‖ < 1 / 16
  refine ⟨?_, hr, ?_⟩
  · rw [norm_div]
    apply (div_lt_one (by linarith : 0 < ‖B.second x.1‖)).mpr
    linarith
  · have he : ((x.2 : ℂ) / B.second x.1) * B.second x.1 = (x.2 : ℂ) := by field_simp
    rwa [he]

/-- The actual two-branch overlap used to glue the total space. -/
def totalOverlap (B : BaseCharts X) :
    OpenPartialHomeomorph (B.exterior × nodeParameterDisk) nodeTotalDomain := by
  classical
  exact (totalFirstBranch B).disjointUnion (totalSecondBranch B)
    (total_branch_sources_disjoint B) (total_branch_targets_disjoint B)

end ArithCoh.Jorgenson.Degeneration.Plumbing
