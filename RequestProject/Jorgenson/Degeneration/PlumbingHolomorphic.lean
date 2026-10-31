module

public import RequestProject.Jorgenson.Degeneration.GluingAtlas
public import RequestProject.Jorgenson.Degeneration.PlumbingCharts
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import RequestProject.Jorgenson.Surface.HolAtlasCore

/-! # Holomorphic compatibility of the constructed plumbing atlas

Only the marked charts on the fixed base are supplied as holomorphic data.
The fiber and its transitions are the previously constructed quotient.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace
open scoped Manifold ContDiff

namespace ArithCoh.Jorgenson.Degeneration.Plumbing

-- `complexModel` and `complexGroupoid` live in `Surface/HolAtlasCore.lean`.

theorem swap_holomorphic (τ : Parameter) : τ.swap ∈ complexGroupoid := by
  rw [complexGroupoid, contDiffGroupoid, mem_groupoid_of_pregroupoid]
  have h : ContDiffOn ℂ ∞ (fun z : ℂ => τ.value / z) {z | z ≠ 0} :=
    contDiffOn_const.div contDiffOn_id (fun z hz => hz)
  constructor <;>
    simpa only [contDiffPregroupoid, complexModel, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, Function.comp_def, Set.preimage_id,
      Set.range_id, Set.inter_univ, Parameter.swap] using h

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X]

omit [IsManifold complexModel ∞ X] in
theorem first_branch_holomorphic_chart (B : BaseCharts X) (τ : Parameter)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X) (c : OpenPartialHomeomorph X ℂ) (hc : c ∈ complexGroupoid.maximalAtlas X) :
    (c.subtypeRestr B.exterior_nonempty).symm.trans
      ((firstBranch B τ).trans (τ.neck.openPartialHomeomorphSubtypeCoe τ.neck_nonempty)) ∈
        complexGroupoid := by
  let f := c.subtypeRestr B.exterior_nonempty
  have hb : c.symm.trans B.first ∈ complexGroupoid :=
    complexGroupoid.compatible_of_mem_maximalAtlas hc hfirst
  apply OpenGluing.groupoid_mem_of_source_subset complexGroupoid hb
  · intro z hz
    have hf : z ∈ f.target := hz.1
    have hv : ((f.symm z : B.exterior) : X) = c.symm z :=
      c.subtypeRestr_symm_apply B.exterior_nonempty hf
    change z ∈ c.target ∧ c.symm z ∈ B.first.source
    refine ⟨c.subtypeRestr_target_subset B.exterior_nonempty hf, ?_⟩
    rw [← hv]
    exact (firstBranch_source B τ (f.symm z) hz.2.1).1
  · intro z hz
    have hf : z ∈ f.target := hz.1
    have hv : ((f.symm z : B.exterior) : X) = c.symm z :=
      c.subtypeRestr_symm_apply B.exterior_nonempty hf
    change ((firstBranch B τ (f.symm z) : τ.neck) : ℂ) = B.first (c.symm z)
    rw [firstBranch_apply B τ (f.symm z) hz.2.1, hv]

omit [IsManifold complexModel ∞ X] in
theorem second_branch_holomorphic_chart (B : BaseCharts X) (τ : Parameter)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X) (c : OpenPartialHomeomorph X ℂ) (hc : c ∈ complexGroupoid.maximalAtlas X) :
    (c.subtypeRestr B.exterior_nonempty).symm.trans
      ((secondBranch B τ).trans (τ.neck.openPartialHomeomorphSubtypeCoe τ.neck_nonempty)) ∈
        complexGroupoid := by
  let f := c.subtypeRestr B.exterior_nonempty
  have hb : (c.symm.trans B.second).trans τ.swap ∈ complexGroupoid :=
    complexGroupoid.trans
      (complexGroupoid.compatible_of_mem_maximalAtlas hc hsecond)
      (swap_holomorphic τ)
  apply OpenGluing.groupoid_mem_of_source_subset complexGroupoid hb
  · intro z hz
    have hf : z ∈ f.target := hz.1
    have hv : ((f.symm z : B.exterior) : X) = c.symm z :=
      c.subtypeRestr_symm_apply B.exterior_nonempty hf
    have hp := (secondBranch_source B τ (f.symm z) hz.2.1).1
    change (z ∈ c.target ∧ c.symm z ∈ B.second.source) ∧ B.second (c.symm z) ≠ 0
    refine ⟨⟨c.subtypeRestr_target_subset B.exterior_nonempty hf, ?_⟩, ?_⟩
    · rwa [← hv]
    · rw [← hv]
      exact norm_pos_iff.mp (by linarith [B.exterior_norm_second (f.symm z) hp])
  · intro z hz
    have hf : z ∈ f.target := hz.1
    have hv : ((f.symm z : B.exterior) : X) = c.symm z :=
      c.subtypeRestr_symm_apply B.exterior_nonempty hf
    change ((secondBranch B τ (f.symm z) : τ.neck) : ℂ) = τ.value / B.second (c.symm z)
    rw [secondBranch_apply B τ (f.symm z) hz.2.1, hv]

omit [IsManifold complexModel ∞ X] in
theorem overlap_holomorphic_chart (B : BaseCharts X) (τ : Parameter)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X) (c : OpenPartialHomeomorph X ℂ) (hc : c ∈ complexGroupoid.maximalAtlas X) :
    (c.subtypeRestr B.exterior_nonempty).symm.trans
      ((overlap B τ).trans (τ.neck.openPartialHomeomorphSubtypeCoe τ.neck_nonempty)) ∈
        complexGroupoid := by
  classical
  exact OpenGluing.transition_disjointUnion complexGroupoid _ _ _ _
    (branch_sources_disjoint B τ) (branch_targets_disjoint B τ)
    (first_branch_holomorphic_chart B τ hfirst c hc) (second_branch_holomorphic_chart B τ hsecond c hc)

theorem first_branch_holomorphic (B : BaseCharts X) (τ : Parameter)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X) (x : B.exterior) :
    ((chartAt ℂ (x : X)).subtypeRestr B.exterior_nonempty).symm.trans
      ((firstBranch B τ).trans (τ.neck.openPartialHomeomorphSubtypeCoe τ.neck_nonempty)) ∈
        complexGroupoid := by
  exact first_branch_holomorphic_chart B τ hfirst (chartAt ℂ (x : X))
    (complexGroupoid.chart_mem_maximalAtlas (x : X))

theorem second_branch_holomorphic (B : BaseCharts X) (τ : Parameter)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X) (x : B.exterior) :
    ((chartAt ℂ (x : X)).subtypeRestr B.exterior_nonempty).symm.trans
      ((secondBranch B τ).trans (τ.neck.openPartialHomeomorphSubtypeCoe τ.neck_nonempty)) ∈
        complexGroupoid := by
  exact second_branch_holomorphic_chart B τ hsecond (chartAt ℂ (x : X))
    (complexGroupoid.chart_mem_maximalAtlas (x : X))

theorem overlap_holomorphic (B : BaseCharts X) (τ : Parameter)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X) (x : B.exterior) :
    ((chartAt ℂ (x : X)).subtypeRestr B.exterior_nonempty).symm.trans
      ((overlap B τ).trans (τ.neck.openPartialHomeomorphSubtypeCoe τ.neck_nonempty)) ∈
        complexGroupoid := by
  classical
  exact OpenGluing.transition_disjointUnion complexGroupoid _ _ _ _
    (branch_sources_disjoint B τ) (branch_targets_disjoint B τ)
    (first_branch_holomorphic B τ hfirst x) (second_branch_holomorphic B τ hsecond x)

theorem lifted_cross_holomorphic (B : BaseCharts X) (τ : Parameter)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X) (x : B.exterior) :
    (fiberChart B τ (Sum.inl x)).symm.trans (fiberChart B τ (Sum.inr ())) ∈ complexGroupoid := by
  apply complexGroupoid.mem_of_eqOnSource (overlap_holomorphic B τ hfirst hsecond x)
  exact OpenGluing.cross_lift_transition (overlap B τ)
    ((chartAt ℂ (x : X)).subtypeRestr B.exterior_nonempty)
    (τ.neck.openPartialHomeomorphSubtypeCoe τ.neck_nonempty)

/-- The previously constructed plumbing atlas is holomorphic, assuming only
that the two fixed marked charts belong to the base's holomorphic atlas. -/
theorem fiber_isManifold (B : BaseCharts X) (τ : Parameter)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X) :
    letI := fiberChartedSpace B τ
    IsManifold complexModel ∞ (Fiber B τ) := by
  letI := fiberChartedSpace B τ
  refine { compatible := ?_ }
  rintro e e' ⟨i, rfl⟩ ⟨j, rfl⟩
  cases i with
  | inl x =>
    cases j with
    | inl y =>
      simp only [fiberChart, OpenPartialHomeomorph.lift_openEmbedding_trans]
      exact complexGroupoid.trans_restricted (chart_mem_atlas ℂ (x : X))
        (chart_mem_atlas ℂ (y : X)) B.exterior_nonempty
    | inr u =>
      cases u
      exact lifted_cross_holomorphic B τ hfirst hsecond x
  | inr u =>
    cases u
    cases j with
    | inl y =>
      have h := complexGroupoid.symm (lifted_cross_holomorphic B τ hfirst hsecond y)
      simpa only [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
        OpenPartialHomeomorph.symm_symm] using h
    | inr v =>
      cases v
      simp only [fiberChart, OpenPartialHomeomorph.lift_openEmbedding_trans]
      exact symm_trans_mem_contDiffGroupoid _

/-- Any holomorphic base chart, not only a preferred chart, lifts to the
maximal atlas of the already constructed complex fiber. -/
theorem lifted_base_chart_mem_maximalAtlas (B : BaseCharts X) (τ : Parameter)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
    (c : OpenPartialHomeomorph X ℂ) (hc : c ∈ complexGroupoid.maximalAtlas X) :
    letI := fiberChartedSpace B τ
    (c.subtypeRestr B.exterior_nonempty).lift_openEmbedding (exterior_openEmbedding B τ) ∈
      complexGroupoid.maximalAtlas (Fiber B τ) := by
  letI := fiberChartedSpace B τ
  intro f hf
  obtain ⟨i, rfl⟩ := hf
  have h : ((c.subtypeRestr B.exterior_nonempty).lift_openEmbedding (exterior_openEmbedding B τ)).symm.trans
      (fiberChart B τ i) ∈ complexGroupoid := by
    cases i with
    | inl x =>
      simp only [fiberChart, OpenPartialHomeomorph.lift_openEmbedding_trans]
      apply complexGroupoid.mem_of_eqOnSource
        (closedUnderRestriction'
          (complexGroupoid.compatible_of_mem_maximalAtlas hc (complexGroupoid.chart_mem_maximalAtlas (x : X)))
          (c.isOpen_inter_preimage_symm B.exterior.isOpen))
      exact c.subtypeRestr_symm_trans_subtypeRestr B.exterior_nonempty (chartAt ℂ (x : X))
    | inr u =>
      cases u
      apply complexGroupoid.mem_of_eqOnSource (overlap_holomorphic_chart B τ hfirst hsecond c hc)
      exact OpenGluing.cross_lift_transition (overlap B τ) (c.subtypeRestr B.exterior_nonempty)
        (τ.neck.openPartialHomeomorphSubtypeCoe τ.neck_nonempty)
  exact ⟨h, by
    have hh := complexGroupoid.symm h
    simpa only [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.symm_symm] using hh⟩

end ArithCoh.Jorgenson.Degeneration.Plumbing
