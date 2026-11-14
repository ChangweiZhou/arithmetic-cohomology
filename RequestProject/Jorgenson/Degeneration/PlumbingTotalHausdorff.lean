module

public import RequestProject.Jorgenson.Degeneration.PlumbingTotalFamily

/-! # Hausdorffness of the total plumbing space

The full overlap graph, including τ=0, is the union of two closed sets.
Each branch is described by the fixed chart inverse and equality of the
actual base-parameter projections. Thus the quotient is Hausdorff by proof.
-/

@[expose] public noncomputable section

open Set Topology

namespace ArithCoh.Jorgenson.Degeneration.Plumbing

variable {X : Type*} [TopologicalSpace X] [T2Space X]

theorem totalFirst_graph (B : BaseCharts X) (x : B.exterior × nodeParameterDisk) (p : nodeTotalDomain) :
    (x ∈ (totalFirstBranch B).source ∧ totalFirstBranch B x = p) ↔
      (x.1 : X) = B.first.symm p.val.1 ∧ x.2 = nodeProjection p := by
  constructor
  · rintro ⟨hx, heq⟩
    have hfst : p.val.1 = B.first x.1 := by rw [← heq, totalFirstBranch_apply B x hx]
    constructor
    · rw [hfst, B.first.left_inv (totalFirstBranch_source B x hx).1]
    · rw [← heq, totalFirstBranch_projection B x hx]
  · rintro ⟨hx, hτ⟩
    have ht : p.val.1 ∈ B.first.target := B.first_disk (by
      simpa [Metric.mem_closedBall, dist_zero_right] using p.property.1.le)
    have hs : (x.1 : X) ∈ B.first.source := by rw [hx]; exact B.first.map_target ht
    have he : B.first x.1 = p.val.1 := by rw [hx, B.first.right_inv ht]
    have hb := totalFirstBranch_mem_source B x hs (by rw [he]; exact p.property.1)
    refine ⟨hb, Subtype.ext ?_⟩
    rw [totalFirstBranch_apply B x hb, he]
    apply Prod.ext
    · rfl
    · change (x.2 : ℂ) / p.val.1 = p.val.2
      have hq : (x.2 : ℂ) = p.val.1 * p.val.2 := congrArg Subtype.val hτ
      have hz : p.val.1 ≠ 0 := by
        rw [← he]
        exact norm_pos_iff.mp (by linarith [B.exterior_norm_first x.1 hs])
      rw [hq]
      field_simp

theorem totalSecond_graph (B : BaseCharts X) (x : B.exterior × nodeParameterDisk) (p : nodeTotalDomain) :
    (x ∈ (totalSecondBranch B).source ∧ totalSecondBranch B x = p) ↔
      (x.1 : X) = B.second.symm p.val.2 ∧ x.2 = nodeProjection p := by
  constructor
  · rintro ⟨hx, heq⟩
    have hsnd : p.val.2 = B.second x.1 := by rw [← heq, totalSecondBranch_apply B x hx]
    constructor
    · rw [hsnd, B.second.left_inv (totalSecondBranch_source B x hx).1]
    · rw [← heq, totalSecondBranch_projection B x hx]
  · rintro ⟨hx, hτ⟩
    have ht : p.val.2 ∈ B.second.target := B.second_disk (by
      simpa [Metric.mem_closedBall, dist_zero_right] using p.property.2.1.le)
    have hs : (x.1 : X) ∈ B.second.source := by rw [hx]; exact B.second.map_target ht
    have he : B.second x.1 = p.val.2 := by rw [hx, B.second.right_inv ht]
    have hb := totalSecondBranch_mem_source B x hs (by rw [he]; exact p.property.2.1)
    refine ⟨hb, Subtype.ext ?_⟩
    rw [totalSecondBranch_apply B x hb, he]
    apply Prod.ext
    · change (x.2 : ℂ) / p.val.2 = p.val.1
      have hq : (x.2 : ℂ) = p.val.1 * p.val.2 := congrArg Subtype.val hτ
      have hz : p.val.2 ≠ 0 := by
        rw [← he]
        exact norm_pos_iff.mp (by linarith [B.exterior_norm_second x.1 hs])
      rw [hq]
      field_simp
    · rfl

theorem totalOverlap_graph (B : BaseCharts X) (x : B.exterior × nodeParameterDisk) (p : nodeTotalDomain) :
    (x ∈ (totalOverlap B).source ∧ totalOverlap B x = p) ↔
      ((x.1 : X) = B.first.symm p.val.1 ∧ x.2 = nodeProjection p) ∨
        ((x.1 : X) = B.second.symm p.val.2 ∧ x.2 = nodeProjection p) := by
  change ((x ∈ (totalFirstBranch B).source ∪ (totalSecondBranch B).source) ∧ _) ↔ _
  constructor
  · rintro ⟨hx | hx, heq⟩
    · exact Or.inl ((totalFirst_graph B x p).mp
        ⟨hx, by rwa [totalOverlap_first B x hx] at heq⟩)
    · exact Or.inr ((totalSecond_graph B x p).mp
        ⟨hx, by rwa [totalOverlap_second B x hx] at heq⟩)
  · rintro (h | h)
    · obtain ⟨hx, heq⟩ := (totalFirst_graph B x p).mpr h
      exact ⟨Or.inl hx, (totalOverlap_first B x hx).trans heq⟩
    · obtain ⟨hx, heq⟩ := (totalSecond_graph B x p).mpr h
      exact ⟨Or.inr hx, (totalOverlap_second B x hx).trans heq⟩

omit [T2Space X] in
theorem total_first_inverse_continuous (B : BaseCharts X) :
    Continuous (fun p : nodeTotalDomain => B.first.symm p.val.1) := by
  apply B.first.continuousOn_symm.comp_continuous (continuous_fst.comp continuous_subtype_val)
  intro p
  apply B.first_disk
  simpa [Metric.mem_closedBall, dist_zero_right] using p.property.1.le

omit [T2Space X] in
theorem total_second_inverse_continuous (B : BaseCharts X) :
    Continuous (fun p : nodeTotalDomain => B.second.symm p.val.2) := by
  apply B.second.continuousOn_symm.comp_continuous (continuous_snd.comp continuous_subtype_val)
  intro p
  apply B.second_disk
  simpa [Metric.mem_closedBall, dist_zero_right] using p.property.2.1.le

theorem totalOverlap_graph_closed (B : BaseCharts X) :
    IsClosed {p : (B.exterior × nodeParameterDisk) × nodeTotalDomain |
      p.1 ∈ (totalOverlap B).source ∧ totalOverlap B p.1 = p.2} := by
  have hc : Continuous (fun p : (B.exterior × nodeParameterDisk) × nodeTotalDomain => (p.1.1 : X)) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
  have hq := isClosed_eq
    (show Continuous (fun p : (B.exterior × nodeParameterDisk) × nodeTotalDomain => p.1.2)
      from continuous_snd.comp continuous_fst)
    (nodeProjection_continuous.comp continuous_snd)
  have h1 := (isClosed_eq hc ((total_first_inverse_continuous B).comp continuous_snd)).inter hq
  have h2 := (isClosed_eq hc ((total_second_inverse_continuous B).comp continuous_snd)).inter hq
  convert h1.union h2 using 1
  ext p
  exact totalOverlap_graph B p.1 p.2

instance totalSpaceHausdorff (B : BaseCharts X) : T2Space (TotalSpace B) :=
  OpenGluing.hausdorff (totalOverlap B) (totalOverlap_graph_closed B)

end ArithCoh.Jorgenson.Degeneration.Plumbing
