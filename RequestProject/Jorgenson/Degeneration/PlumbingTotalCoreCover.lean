module

public import RequestProject.Jorgenson.Degeneration.PlumbingTotalFiber

/-! # A fixed compact-core cover for the total plumbing family

The same exterior core works for every parameter including zero. Any point
not represented there lies in the local node core with both coordinate
norms at most 1/2. This provides the geometric compactness input for
properness of the actual smoothing projection.
-/

@[expose] public noncomputable section

open Set Topology

namespace ArithCoh.Jorgenson.Degeneration.Plumbing

variable {X : Type*} [TopologicalSpace X] [T2Space X]

def totalNeckCore : Set nodeTotalDomain := {p | ‖p.val.1‖ ≤ (1 / 2 : ℝ) ∧ ‖p.val.2‖ ≤ (1 / 2 : ℝ)}

theorem totalGlue_first (B : BaseCharts X) (x : B.exterior × nodeParameterDisk)
    (hx : x ∈ (totalFirstBranch B).source) :
    totalExteriorInclusion B x = totalNeckInclusion B (totalFirstBranch B x) := by
  apply (OpenGluing.left_eq_right (totalOverlap B) _ _).mpr
  exact ⟨Or.inl hx, totalOverlap_first B x hx⟩

theorem totalGlue_second (B : BaseCharts X) (x : B.exterior × nodeParameterDisk)
    (hx : x ∈ (totalSecondBranch B).source) :
    totalExteriorInclusion B x = totalNeckInclusion B (totalSecondBranch B x) := by
  apply (OpenGluing.left_eq_right (totalOverlap B) _ _).mpr
  exact ⟨Or.inr hx, totalOverlap_second B x hx⟩

theorem total_branch_ratio_small {z : ℂ} (hz : (1 / 4 : ℝ) < ‖z‖) (q : nodeParameterDisk) :
    ‖(q : ℂ) / z‖ ≤ (1 / 2 : ℝ) := by
  have hq : ‖(q : ℂ)‖ < (1 / 16 : ℝ) := by
    simpa [nodeParameterDisk, Metric.mem_ball, dist_zero_right] using q.property
  rw [norm_div]
  apply (div_le_iff₀ (by linarith : 0 < ‖z‖)).mpr
  linarith

/-- Uniform two-piece core cover of the actual total space. -/
theorem total_core_cover (B : BaseCharts X) (p : TotalSpace B) :
    (∃ x : B.exterior × nodeParameterDisk, x.1 ∈ exteriorCore B ∧ totalExteriorInclusion B x = p) ∨
      ∃ y : nodeTotalDomain, y ∈ totalNeckCore ∧ totalNeckInclusion B y = p := by
  classical
  rcases totalCover B p with ⟨⟨x, q⟩, rfl⟩ | ⟨y, rfl⟩
  · by_cases hx : x ∈ exteriorCore B
    · exact Or.inl ⟨(x, q), hx, rfl⟩
    · have hdel : (x : X) ∈ B.first.symm '' Metric.ball 0 (1 / 2) ∪
          B.second.symm '' Metric.ball 0 (1 / 2) := not_not.mp hx
      rcases hdel with ⟨z, hz, heq⟩ | ⟨w, hw, heq⟩
      · have hzt := half_ball_subset B.first_disk hz
        have hs : (x : X) ∈ B.first.source := heq ▸ B.first.map_target hzt
        have he : B.first x = z := by rw [← heq, B.first.right_inv hzt]
        have hr : ‖B.first x‖ < (1 / 2 : ℝ) := by
          rw [he]
          simpa [Metric.mem_ball, dist_zero_right] using hz
        have hb := totalFirstBranch_mem_source B (x, q) hs (by linarith)
        refine Or.inr ⟨totalFirstBranch B (x, q), ?_, (totalGlue_first B (x, q) hb).symm⟩
        rw [totalNeckCore, Set.mem_setOf_eq, totalFirstBranch_apply B (x, q) hb]
        exact ⟨hr.le, total_branch_ratio_small (B.exterior_norm_first x hs) q⟩
      · have hwt := half_ball_subset B.second_disk hw
        have hs : (x : X) ∈ B.second.source := heq ▸ B.second.map_target hwt
        have he : B.second x = w := by rw [← heq, B.second.right_inv hwt]
        have hr : ‖B.second x‖ < (1 / 2 : ℝ) := by
          rw [he]
          simpa [Metric.mem_ball, dist_zero_right] using hw
        have hb := totalSecondBranch_mem_source B (x, q) hs (by linarith)
        refine Or.inr ⟨totalSecondBranch B (x, q), ?_, (totalGlue_second B (x, q) hb).symm⟩
        rw [totalNeckCore, Set.mem_setOf_eq, totalSecondBranch_apply B (x, q) hb]
        exact ⟨total_branch_ratio_small (B.exterior_norm_second x hs) q, hr.le⟩
  · by_cases h1 : ‖y.val.1‖ ≤ (1 / 2 : ℝ)
    · by_cases h2 : ‖y.val.2‖ ≤ (1 / 2 : ℝ)
      · exact Or.inr ⟨y, ⟨h1, h2⟩, rfl⟩
      · have ht : y.val.2 ∈ B.second.target := B.second_disk (by
          simpa [Metric.mem_closedBall, dist_zero_right] using y.property.2.1.le)
        have hs := B.second.map_target ht
        have he := B.second.right_inv ht
        have hcore := second_outer_mem_core B hs (by rw [he]; exact le_of_not_ge h2)
        let x : B.exterior := ⟨B.second.symm y.val.2, baseCore_subset_exterior B hcore⟩
        refine Or.inl ⟨(x, nodeProjection y), hcore, ?_⟩
        apply (OpenGluing.left_eq_right (totalOverlap B) _ _).mpr
        exact (totalOverlap_graph B _ _).mpr (Or.inr ⟨rfl, rfl⟩)
    · have ht : y.val.1 ∈ B.first.target := B.first_disk (by
        simpa [Metric.mem_closedBall, dist_zero_right] using y.property.1.le)
      have hs := B.first.map_target ht
      have he := B.first.right_inv ht
      have hcore := first_outer_mem_core B hs (by rw [he]; exact le_of_not_ge h1)
      let x : B.exterior := ⟨B.first.symm y.val.1, baseCore_subset_exterior B hcore⟩
      refine Or.inl ⟨(x, nodeProjection y), hcore, ?_⟩
      apply (OpenGluing.left_eq_right (totalOverlap B) _ _).mpr
      exact (totalOverlap_graph B _ _).mpr (Or.inl ⟨rfl, rfl⟩)

end ArithCoh.Jorgenson.Degeneration.Plumbing
