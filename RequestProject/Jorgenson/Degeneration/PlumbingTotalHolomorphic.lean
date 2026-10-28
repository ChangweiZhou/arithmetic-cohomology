module

public import RequestProject.Jorgenson.Degeneration.PlumbingTotalCharts

/-! # Holomorphic sewing transitions on the actual total plumbing space -/

@[expose] public noncomputable section

open Set Topology TopologicalSpace
open scoped ContDiff

namespace ArithCoh.Jorgenson.Degeneration.Plumbing

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X]

omit [IsManifold complexModel ∞ X] in
theorem total_first_branch_holomorphic (B : BaseCharts X)
    (hmark : B.first ∈ complexGroupoid.maximalAtlas X)
    (c : OpenPartialHomeomorph X ℂ) (hc : c ∈ complexGroupoid.maximalAtlas X) :
    (totalBaseChart B c).symm.trans ((totalFirstBranch B).trans
      (nodeTotalDomain.openPartialHomeomorphSubtypeCoe inferInstance)) ∈
        contDiffGroupoid ∞ nodeComplexModel := by
  let f := totalBaseChart B c
  let e := (c.symm.trans B.first).prod (OpenPartialHomeomorph.refl ℂ)
  have hb : e ∈ contDiffGroupoid ∞ nodeComplexModel := by
    rw [nodeComplexModel, modelWithCornersSelf_prod]
    exact contDiffGroupoid_prod
      (complexGroupoid.compatible_of_mem_maximalAtlas hc hmark)
      (complexGroupoid.id_mem)
  have he := (contDiffGroupoid ∞ nodeComplexModel).trans hb nodeFirstCoordinate_holomorphic
  apply OpenGluing.groupoid_mem_of_source_subset (contDiffGroupoid ∞ nodeComplexModel) he
  · intro z hz
    have hct : z.1 ∈ c.target := c.subtypeRestr_target_subset B.exterior_nonempty hz.1.1
    have hv : (((f.symm z).1 : B.exterior) : X) = c.symm z.1 :=
      c.subtypeRestr_symm_apply B.exterior_nonempty hz.1.1
    have hp := (totalFirstBranch_source B (f.symm z) hz.2.1).1
    have hn : B.first (c.symm z.1) ≠ 0 := by
      rw [← hv]
      exact norm_pos_iff.mp (by linarith [B.exterior_norm_first (f.symm z).1 hp])
    refine ⟨⟨⟨hct, ?_⟩, mem_univ _⟩, ?_⟩
    · change c.symm z.1 ∈ B.first.source
      rwa [← hv]
    · exact hn
  · intro z hz
    have hv : (((f.symm z).1 : B.exterior) : X) = c.symm z.1 :=
      c.subtypeRestr_symm_apply B.exterior_nonempty hz.1.1
    have hq : (((f.symm z).2 : nodeParameterDisk) : ℂ) = z.2 :=
      (nodeParameterDisk.openPartialHomeomorphSubtypeCoe inferInstance).right_inv hz.1.2
    change (totalFirstBranch B (f.symm z)).val = nodeFirstCoordinate (e z)
    rw [totalFirstBranch_apply B (f.symm z) hz.2.1, hv, hq]
    rfl

omit [IsManifold complexModel ∞ X] in
theorem total_second_branch_holomorphic (B : BaseCharts X)
    (hmark : B.second ∈ complexGroupoid.maximalAtlas X)
    (c : OpenPartialHomeomorph X ℂ) (hc : c ∈ complexGroupoid.maximalAtlas X) :
    (totalBaseChart B c).symm.trans ((totalSecondBranch B).trans
      (nodeTotalDomain.openPartialHomeomorphSubtypeCoe inferInstance)) ∈
        contDiffGroupoid ∞ nodeComplexModel := by
  let f := totalBaseChart B c
  let e := (c.symm.trans B.second).prod (OpenPartialHomeomorph.refl ℂ)
  have hb : e ∈ contDiffGroupoid ∞ nodeComplexModel := by
    rw [nodeComplexModel, modelWithCornersSelf_prod]
    exact contDiffGroupoid_prod
      (complexGroupoid.compatible_of_mem_maximalAtlas hc hmark)
      (complexGroupoid.id_mem)
  have he := (contDiffGroupoid ∞ nodeComplexModel).trans hb nodeSecondCoordinate_holomorphic
  apply OpenGluing.groupoid_mem_of_source_subset (contDiffGroupoid ∞ nodeComplexModel) he
  · intro z hz
    have hct : z.1 ∈ c.target := c.subtypeRestr_target_subset B.exterior_nonempty hz.1.1
    have hv : (((f.symm z).1 : B.exterior) : X) = c.symm z.1 :=
      c.subtypeRestr_symm_apply B.exterior_nonempty hz.1.1
    have hp := (totalSecondBranch_source B (f.symm z) hz.2.1).1
    have hn : B.second (c.symm z.1) ≠ 0 := by
      rw [← hv]
      exact norm_pos_iff.mp (by linarith [B.exterior_norm_second (f.symm z).1 hp])
    refine ⟨⟨⟨hct, ?_⟩, mem_univ _⟩, ?_⟩
    · change c.symm z.1 ∈ B.second.source
      rwa [← hv]
    · exact ⟨hn, mem_univ _⟩
  · intro z hz
    have hv : (((f.symm z).1 : B.exterior) : X) = c.symm z.1 :=
      c.subtypeRestr_symm_apply B.exterior_nonempty hz.1.1
    have hq : (((f.symm z).2 : nodeParameterDisk) : ℂ) = z.2 :=
      (nodeParameterDisk.openPartialHomeomorphSubtypeCoe inferInstance).right_inv hz.1.2
    change (totalSecondBranch B (f.symm z)).val = nodeSecondCoordinate (e z)
    rw [totalSecondBranch_apply B (f.symm z) hz.2.1, hv, hq]
    rfl

omit [IsManifold complexModel ∞ X] in
theorem total_overlap_holomorphic (B : BaseCharts X)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
    (c : OpenPartialHomeomorph X ℂ) (hc : c ∈ complexGroupoid.maximalAtlas X) :
    (totalBaseChart B c).symm.trans ((totalOverlap B).trans
      (nodeTotalDomain.openPartialHomeomorphSubtypeCoe inferInstance)) ∈
        contDiffGroupoid ∞ nodeComplexModel := by
  classical
  exact OpenGluing.transition_disjointUnion (contDiffGroupoid ∞ nodeComplexModel)
    _ _ _ _ (total_branch_sources_disjoint B) (total_branch_targets_disjoint B)
    (total_first_branch_holomorphic B hfirst c hc) (total_second_branch_holomorphic B hsecond c hc)

theorem total_lifted_cross_holomorphic (B : BaseCharts X)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X) (x : B.exterior) :
    (totalChart B (Sum.inl x)).symm.trans (totalChart B (Sum.inr ())) ∈
      contDiffGroupoid ∞ nodeComplexModel := by
  apply (contDiffGroupoid ∞ nodeComplexModel).mem_of_eqOnSource
    (total_overlap_holomorphic B hfirst hsecond (chartAt ℂ (x : X))
      (complexGroupoid.chart_mem_maximalAtlas (x : X)))
  exact OpenGluing.cross_lift_transition (totalOverlap B) (totalBaseChart B (chartAt ℂ (x : X)))
    (nodeTotalDomain.openPartialHomeomorphSubtypeCoe inferInstance)

/-- The actual Hausdorff total quotient is a complex two-dimensional
manifold, with its previously constructed covering atlas. -/
theorem total_isManifold (B : BaseCharts X)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X) :
    letI := totalChartedSpace B
    IsManifold nodeComplexModel ∞ (TotalSpace B) := by
  letI := totalChartedSpace B
  refine { compatible := ?_ }
  rintro e e' ⟨i, rfl⟩ ⟨j, rfl⟩
  cases i with
  | inl x =>
    cases j with
    | inl y =>
      simp only [totalChart, OpenPartialHomeomorph.lift_openEmbedding_trans,
        totalBaseChart, OpenPartialHomeomorph.prod_symm_trans_prod]
      rw [nodeComplexModel, modelWithCornersSelf_prod]
      apply contDiffGroupoid_prod
      · exact complexGroupoid.trans_restricted (chart_mem_atlas ℂ (x : X))
          (chart_mem_atlas ℂ (y : X)) B.exterior_nonempty
      · exact symm_trans_mem_contDiffGroupoid _
    | inr u =>
      cases u
      exact total_lifted_cross_holomorphic B hfirst hsecond x
  | inr u =>
    cases u
    cases j with
    | inl y =>
      have h := (contDiffGroupoid ∞ nodeComplexModel).symm
        (total_lifted_cross_holomorphic B hfirst hsecond y)
      simpa only [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
        OpenPartialHomeomorph.symm_symm] using h
    | inr v =>
      cases v
      simp only [totalChart, OpenPartialHomeomorph.lift_openEmbedding_trans]
      exact symm_trans_mem_contDiffGroupoid _

end ArithCoh.Jorgenson.Degeneration.Plumbing
