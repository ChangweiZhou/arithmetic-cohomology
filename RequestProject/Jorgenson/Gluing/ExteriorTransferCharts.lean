module

public import RequestProject.Jorgenson.Gluing.ExteriorIsoSmooth

/-!
# The exterior transfer, part 1: chart geometry of the plumbing fibre (T5/T6)

Point-level description of the charts of the plumbing spin line `plumbingSpinLineAtlas`
(`differentialChart B τ S`):

* exterior charts `inl k` (the base chart `S.chart k` restricted to `B.exterior`):
  `inl_target_iff`, `inl_symm`, `inl_apply`, `inl_source_iff`;
* the neck chart `inr ()` (target `τ.neck`): `inr_symm`, `inr_apply`, `inr_source`;
* the gluing at the two ends: `ext_eq_neck_first` (`x ↔ z = B.first x`),
  `ext_eq_neck_second` (`x ↔ z = τ / B.second x`).
-/

@[expose] public noncomputable section

open scoped ContDiff Topology Manifold
open Set Filter
open ArithCoh.Archimedean.AtlasPort
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.Conformal ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration.SpinGeometry

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.ExteriorTransfer

section Charts

variable {X : Type} [TopologicalSpace X] [T2Space X] (B : BaseCharts X) (τ : Parameter)
  (S : FiniteHolAtlas X)

theorem inl_target_iff (k : S.ι) (z : ℂ) :
    z ∈ (differentialChart B τ S (Sum.inl k)).target ↔
      z ∈ (S.chart k).target ∧ (S.chart k).symm z ∈ (B.exterior : Set X) := by
  change z ∈ (((S.chart k).subtypeRestr B.exterior_nonempty).lift_openEmbedding
    (exterior_openEmbedding B τ)).target ↔ _
  rw [OpenPartialHomeomorph.lift_openEmbedding_target, OpenPartialHomeomorph.subtypeRestr_def]
  simp only [OpenPartialHomeomorph.trans_target, mem_inter_iff, mem_preimage,
    TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target]

theorem inl_symm (k : S.ι) {z : ℂ} (hz : z ∈ (S.chart k).target)
    (hx : (S.chart k).symm z ∈ (B.exterior : Set X)) :
    (differentialChart B τ S (Sum.inl k)).symm z =
      exteriorInclusion B τ ⟨(S.chart k).symm z, hx⟩ := by
  have ht : z ∈ ((S.chart k).subtypeRestr B.exterior_nonempty).target :=
    (inl_target_iff B τ S k z).2 ⟨hz, hx⟩
  change exteriorInclusion B τ (((S.chart k).subtypeRestr B.exterior_nonempty).symm z) = _
  have h := (S.chart k).subtypeRestr_symm_apply B.exterior_nonempty ht
  simp only [Function.comp_apply] at h
  congr 1
  exact Subtype.ext h

theorem inl_apply (k : S.ι) (x : B.exterior) :
    differentialChart B τ S (Sum.inl k) (exteriorInclusion B τ x) = S.chart k x := by
  change ((S.chart k).subtypeRestr B.exterior_nonempty).lift_openEmbedding
    (exterior_openEmbedding B τ) (exteriorInclusion B τ x) = _
  rw [OpenPartialHomeomorph.lift_openEmbedding_apply]
  rfl

theorem inl_source_iff (k : S.ι) (x : B.exterior) :
    exteriorInclusion B τ x ∈ (differentialChart B τ S (Sum.inl k)).source ↔
      (x : X) ∈ (S.chart k).source := by
  change exteriorInclusion B τ x ∈ (((S.chart k).subtypeRestr B.exterior_nonempty).lift_openEmbedding
    (exterior_openEmbedding B τ)).source ↔ _
  rw [OpenPartialHomeomorph.lift_openEmbedding_source,
    (exterior_openEmbedding B τ).injective.mem_set_image, OpenPartialHomeomorph.subtypeRestr_source]
  exact Iff.rfl

theorem inr_symm {z : ℂ} (hz : z ∈ τ.neck) :
    (differentialChart B τ S (Sum.inr ())).symm z = neckInclusion B τ ⟨z, hz⟩ := by
  change neckInclusion B τ ((τ.neck.openPartialHomeomorphSubtypeCoe τ.neck_nonempty).symm z) = _
  congr 1
  apply Subtype.ext
  exact (τ.neck.openPartialHomeomorphSubtypeCoe τ.neck_nonempty).right_inv
    (by simpa using hz)

theorem inr_apply (z : τ.neck) :
    differentialChart B τ S (Sum.inr ()) (neckInclusion B τ z) = (z : ℂ) := by
  change (τ.neck.openPartialHomeomorphSubtypeCoe τ.neck_nonempty).lift_openEmbedding
    (neck_openEmbedding B τ) (neckInclusion B τ z) = _
  rw [OpenPartialHomeomorph.lift_openEmbedding_apply]
  rfl

theorem inr_source (z : τ.neck) :
    neckInclusion B τ z ∈ (differentialChart B τ S (Sum.inr ())).source := by
  change neckInclusion B τ z ∈ ((τ.neck.openPartialHomeomorphSubtypeCoe
    τ.neck_nonempty).lift_openEmbedding (neck_openEmbedding B τ)).source
  rw [OpenPartialHomeomorph.lift_openEmbedding_source]
  exact ⟨z, by simp, rfl⟩

theorem inr_target : (differentialChart B τ S (Sum.inr ())).target = τ.neck := by
  simp only [differentialChart, liftedChart, OpenPartialHomeomorph.lift_openEmbedding_target,
    neckDifferentialAtlas, TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target]

theorem first_mem_neck (x : B.exterior) (hx : (x : X) ∈ B.first.source)
    (h1 : ‖B.first x‖ < 1) : B.first x ∈ τ.neck := by
  have := B.exterior_norm_first x hx
  exact ⟨by linarith [τ.small], h1⟩

theorem second_ne_zero (x : B.exterior) (hx : (x : X) ∈ B.second.source) : B.second x ≠ 0 := by
  have := B.exterior_norm_second x hx
  exact norm_pos_iff.mp (by linarith)

theorem second_mem_neck (x : B.exterior) (hx : (x : X) ∈ B.second.source)
    (h1 : ‖B.second x‖ < 1) : τ.value / B.second x ∈ τ.neck := by
  have hr := B.exterior_norm_second x hx
  have hpos : 0 < ‖B.second x‖ := by linarith
  have ht := norm_pos_iff.mpr τ.nonzero
  change ‖τ.value‖ < ‖τ.value / B.second x‖ ∧ ‖τ.value / B.second x‖ < 1
  rw [norm_div]
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; linarith [τ.small]

/-- **First end gluing**: an exterior point of the first collar is the neck point `B.first x`. -/
theorem ext_eq_neck_first (x : B.exterior) (hx : (x : X) ∈ B.first.source)
    (h1 : ‖B.first x‖ < 1) :
    exteriorInclusion B τ x = neckInclusion B τ ⟨B.first x, first_mem_neck B τ x hx h1⟩ := by
  apply (OpenGluing.left_eq_right (overlap B τ) x _).2
  have hs := firstBranch_mem_source B τ x hx h1
  refine ⟨Or.inl hs, ?_⟩
  rw [overlap_first B τ x hs]
  exact Subtype.ext (firstBranch_apply B τ x hs)

/-- **Second end gluing**: an exterior point of the second collar is the neck point
`τ / B.second x`. -/
theorem ext_eq_neck_second (x : B.exterior) (hx : (x : X) ∈ B.second.source)
    (h1 : ‖B.second x‖ < 1) :
    exteriorInclusion B τ x =
      neckInclusion B τ ⟨τ.value / B.second x, second_mem_neck B τ x hx h1⟩ := by
  apply (OpenGluing.left_eq_right (overlap B τ) x _).2
  have hs := secondBranch_mem_source B τ x hx h1
  refine ⟨Or.inr hs, ?_⟩
  rw [overlap_second B τ x hs]
  exact Subtype.ext (secondBranch_apply B τ x hs)

/-- A neck point is exterior iff it lies on one of the two branches. -/
theorem neck_eq_ext_iff (z : τ.neck) (x : B.exterior) :
    exteriorInclusion B τ x = neckInclusion B τ z ↔
      (x : X) = B.first.symm (z : ℂ) ∨ (x : X) = B.second.symm (τ.value / (z : ℂ)) := by
  exact (OpenGluing.left_eq_right (overlap B τ) x z).trans (overlap_graph B τ x z)

end Charts

end ArithCoh.Jorgenson.Gluing.ExteriorTransfer
