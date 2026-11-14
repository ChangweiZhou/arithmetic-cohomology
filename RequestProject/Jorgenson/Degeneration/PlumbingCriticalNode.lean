module

public import RequestProject.Jorgenson.Degeneration.PlumbingTotalProjection
public import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-! # The smoothing projection has exactly one critical point

The actual projection in every total-space chart has its proved coordinate
expression. Differentiating these actual expressions proves that the only
critical point of the global holomorphic smoothing map is the ordinary node.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace Filter
open scoped ContDiff

namespace ArithCoh.Jorgenson.Degeneration.Plumbing

variable {X : Type*} [TopologicalSpace X] [T2Space X]

theorem centralNode_not_exterior (B : BaseCharts X) (x : B.exterior × nodeParameterDisk) :
    totalExteriorInclusion B x ≠ centralNode B := by
  intro h
  have hg := (totalOverlap_graph B x ⟨(0, 0), by norm_num [nodeTotalDomain]⟩).mp
    ((OpenGluing.left_eq_right (totalOverlap B) _ _).mp h)
  rcases hg with hg | hg
  · exact x.1.property (Or.inl ⟨0, by norm_num [Metric.mem_closedBall, dist_zero_right], hg.1.symm⟩)
  · exact x.1.property (Or.inr ⟨0, by norm_num [Metric.mem_closedBall, dist_zero_right], hg.1.symm⟩)

variable [ChartedSpace ℂ X]

theorem totalProjection_chart_fderiv (B : BaseCharts X) (i : B.exterior ⊕ Unit)
    {z : ℂ × ℂ} (hz : z ∈ (totalChart B i).target) :
    fderiv ℂ (fun w => ((totalProjection B ((totalChart B i).symm w)) : ℂ)) z =
      fderiv ℂ (projectionChartPolynomial B i) z := by
  have he : (fun w => ((totalProjection B ((totalChart B i).symm w)) : ℂ)) =ᶠ[𝓝 z]
      projectionChartPolynomial B i := by
    filter_upwards [(totalChart B i).open_target.mem_nhds hz] with w hw
    exact totalProjection_in_chart B i w hw
  exact he.fderiv_eq

/-- In every actual covering chart the critical point is exactly the node. -/
theorem totalProjection_critical_in_chart (B : BaseCharts X) (i : B.exterior ⊕ Unit)
    {z : ℂ × ℂ} (hz : z ∈ (totalChart B i).target) :
    fderiv ℂ (fun w => ((totalProjection B ((totalChart B i).symm w)) : ℂ)) z = 0 ↔
      (totalChart B i).symm z = centralNode B := by
  rw [totalProjection_chart_fderiv B i hz]
  cases i with
  | inl x =>
    change fderiv ℂ Prod.snd z = 0 ↔ _
    rw [fderiv_snd]
    have hn : (ContinuousLinearMap.snd ℂ ℂ ℂ) ≠ 0 := by
      intro h
      have he := congrArg (fun L : (ℂ × ℂ) →L[ℂ] ℂ => L (0, 1)) h
      simpa using he
    constructor
    · intro h
      exact False.elim (hn h)
    · intro h
      exact False.elim (centralNode_not_exterior B _ h)
  | inr u =>
    cases u
    change fderiv ℂ (fun q : ℂ × ℂ => q.1 * q.2) z = 0 ↔ _
    rw [nodeProduct_deriv_eq_zero_iff]
    constructor
    · rintro rfl
      apply congrArg (totalNeckInclusion B)
      apply Subtype.ext
      exact (nodeTotalDomain.openPartialHomeomorphSubtypeCoe inferInstance).right_inv hz
    · intro h
      have he := (totalNeck_openEmbedding B).injective h
      have hc : ((nodeTotalDomain.openPartialHomeomorphSubtypeCoe inferInstance).symm z).val = (0, 0) :=
        congrArg Subtype.val he
      exact ((nodeTotalDomain.openPartialHomeomorphSubtypeCoe inferInstance).right_inv hz).symm.trans hc

/-- The manifold derivative of the actual holomorphic smoothing projection
vanishes at exactly the actual global node. -/
theorem totalProjection_mfderiv_eq_zero_iff (B : BaseCharts X) [IsManifold complexModel ∞ X]
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X) (p : TotalSpace B) :
    letI := totalChartedSpace B
    mfderiv nodeComplexModel complexModel (fun q => ((totalProjection B q) : ℂ)) p = 0 ↔ p = centralNode B := by
  letI := totalChartedSpace B
  letI := total_isManifold B hfirst hsecond
  have hm := (totalProjection_holomorphic B hfirst hsecond).mdifferentiableAt
    (by norm_num : (∞ : WithTop ℕ∞) ≠ 0) (x := p)
  let i := (total_chart_cover B p).choose
  have hp : p ∈ (totalChart B i).source := (total_chart_cover B p).choose_spec
  have h := totalProjection_critical_in_chart B i ((totalChart B i).map_source hp)
  rw [(totalChart B i).left_inv hp] at h
  rw [mfderiv, if_pos hm]
  simpa only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend, nodeComplexModel,
    complexModel, modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl,
    chartAt_self_eq, OpenPartialHomeomorph.refl_partialEquiv, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe, Function.id_comp, Function.comp_def, modelWithCornersSelf_coe,
    Set.range_id, fderivWithin_univ] using h

end ArithCoh.Jorgenson.Degeneration.Plumbing
