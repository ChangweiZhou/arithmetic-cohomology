module

public import RequestProject.Jorgenson.Degeneration.PlumbingFamily

/-!
# Compactness of the constructed plumbing fibers

A closed core in the compact normalization and a closed subannulus in the
neck cover the quotient. Compactness is thus proved, not included as a field
of the plumbing datum. Smooth and holomorphic compatibility are separate.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace

namespace ArithCoh.Jorgenson.Degeneration.Plumbing

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- The fixed closed base core removes open coordinate disks of radius 1/2. -/
def baseCore (B : BaseCharts X) : Set X :=
  (B.first.symm '' Metric.ball 0 (1 / 2) ∪ B.second.symm '' Metric.ball 0 (1 / 2))ᶜ

omit [T2Space X] in
theorem half_ball_subset {e : OpenPartialHomeomorph X ℂ}
    (he : Metric.closedBall (0 : ℂ) 1 ⊆ e.target) : Metric.ball (0 : ℂ) (1 / 2) ⊆ e.target := by
  intro z hz
  apply he
  have h : ‖z‖ < (1 / 2 : ℝ) := by simpa [Metric.mem_ball, dist_zero_right] using hz
  simpa [Metric.mem_closedBall, dist_zero_right] using (show ‖z‖ ≤ (1 : ℝ) by linarith)

omit [T2Space X] in
theorem baseCore_closed (B : BaseCharts X) : IsClosed (baseCore B) := by
  apply IsOpen.isClosed_compl
  exact (B.first.symm.isOpen_image_of_subset_source Metric.isOpen_ball
    (half_ball_subset B.first_disk)).union
      (B.second.symm.isOpen_image_of_subset_source Metric.isOpen_ball (half_ball_subset B.second_disk))

theorem baseCore_subset_exterior (B : BaseCharts X) : baseCore B ⊆ B.exterior := by
  intro x hx
  rintro (⟨z, hz, heq⟩ | ⟨z, hz, heq⟩)
  · apply hx
    exact Or.inl ⟨z, by
      have h : ‖z‖ ≤ (1 / 4 : ℝ) := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      simpa [Metric.mem_ball, dist_zero_right] using (show ‖z‖ < (1 / 2 : ℝ) by linarith), heq⟩
  · apply hx
    exact Or.inr ⟨z, by
      have h : ‖z‖ ≤ (1 / 4 : ℝ) := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      simpa [Metric.mem_ball, dist_zero_right] using (show ‖z‖ < (1 / 2 : ℝ) by linarith), heq⟩

def exteriorCore (B : BaseCharts X) : Set B.exterior := Subtype.val ⁻¹' baseCore B

theorem exteriorCore_compact [CompactSpace X] (B : BaseCharts X) : IsCompact (exteriorCore B) := by
  rw [Subtype.isCompact_iff]
  have h : Subtype.val '' exteriorCore B = baseCore B := by
    ext x
    exact ⟨fun ⟨y, hy, heq⟩ => heq ▸ hy,
      fun hx => ⟨⟨x, baseCore_subset_exterior B hx⟩, hx, rfl⟩⟩
  rw [h]
  exact (baseCore_closed B).isCompact

/-- A closed subannulus, avoiding both ends of the open neck. -/
def neckCore (τ : Parameter) : Set τ.neck :=
  {z | 2 * ‖τ.value‖ ≤ ‖(z : ℂ)‖ ∧ ‖(z : ℂ)‖ ≤ 1 / 2}

theorem neckCore_compact (τ : Parameter) : IsCompact (neckCore τ) := by
  rw [Subtype.isCompact_iff]
  have h : Subtype.val '' neckCore τ = {z : ℂ | 2 * ‖τ.value‖ ≤ ‖z‖ ∧ ‖z‖ ≤ 1 / 2} := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩; exact hw
    · intro hz
      have hn : ‖τ.value‖ < ‖z‖ := by nlinarith [hz.1, norm_pos_iff.mpr τ.nonzero]
      exact ⟨⟨z, ⟨hn, by linarith [hz.2]⟩⟩, hz, rfl⟩
  rw [h]
  apply (isCompact_closedBall (0 : ℂ) (1 / 2)).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
  intro z hz
  simpa [Metric.mem_closedBall, dist_zero_right] using hz.2

omit [T2Space X] in
theorem first_outer_mem_core (B : BaseCharts X) {x : X}
    (hx : x ∈ B.first.source) (hr : (1 / 2 : ℝ) ≤ ‖B.first x‖) : x ∈ baseCore B := by
  rintro (⟨z, hz, heq⟩ | ⟨z, hz, heq⟩)
  · have hn : ‖z‖ < (1 / 2 : ℝ) := by simpa [Metric.mem_ball, dist_zero_right] using hz
    rw [← heq, B.first.right_inv (half_ball_subset B.first_disk hz)] at hr
    linarith
  · exact Set.disjoint_left.mp B.disjoint hx
      (heq ▸ B.second.map_target (half_ball_subset B.second_disk hz))

omit [T2Space X] in
theorem second_outer_mem_core (B : BaseCharts X) {x : X}
    (hx : x ∈ B.second.source) (hr : (1 / 2 : ℝ) ≤ ‖B.second x‖) : x ∈ baseCore B := by
  rintro (⟨z, hz, heq⟩ | ⟨z, hz, heq⟩)
  · exact Set.disjoint_left.mp B.disjoint
      (heq ▸ B.first.map_target (half_ball_subset B.first_disk hz)) hx
  · have hn : ‖z‖ < (1 / 2 : ℝ) := by simpa [Metric.mem_ball, dist_zero_right] using hz
    rw [← heq, B.second.right_inv (half_ball_subset B.second_disk hz)] at hr
    linarith

theorem glue_first (B : BaseCharts X) (τ : Parameter) (x : B.exterior)
    (hx : x ∈ (firstBranch B τ).source) :
    exteriorInclusion B τ x = neckInclusion B τ (firstBranch B τ x) := by
  apply (OpenGluing.left_eq_right (overlap B τ) _ _).mpr
  exact ⟨by rw [overlap_source]; exact Or.inl hx, overlap_first B τ x hx⟩

theorem glue_second (B : BaseCharts X) (τ : Parameter) (x : B.exterior)
    (hx : x ∈ (secondBranch B τ).source) :
    exteriorInclusion B τ x = neckInclusion B τ (secondBranch B τ x) := by
  apply (OpenGluing.left_eq_right (overlap B τ) _ _).mpr
  exact ⟨by rw [overlap_source]; exact Or.inr hx, overlap_second B τ x hx⟩

/-- The explicit compact pieces cover every point of the quotient. -/
theorem compact_core_cover (B : BaseCharts X) (τ : Parameter) (p : Fiber B τ) :
    p ∈ exteriorInclusion B τ '' exteriorCore B ∪ neckInclusion B τ '' neckCore τ := by
  classical
  rcases fiber_cover B τ p with ⟨x, rfl⟩ | ⟨z, rfl⟩
  · by_cases hc : (x : X) ∈ baseCore B
    · exact Or.inl ⟨x, hc, rfl⟩
    · have hu : (x : X) ∈ B.first.symm '' Metric.ball 0 (1 / 2) ∪
          B.second.symm '' Metric.ball 0 (1 / 2) := not_not.mp hc
      rcases hu with ⟨w, hw, heq⟩ | ⟨w, hw, heq⟩
      · have hn : ‖w‖ < (1 / 2 : ℝ) := by simpa [Metric.mem_ball, dist_zero_right] using hw
        have ht := half_ball_subset B.first_disk hw
        have hx : (x : X) ∈ B.first.source := heq ▸ B.first.map_target ht
        have he : B.first x = w := by rw [← heq, B.first.right_inv ht]
        have hs := firstBranch_mem_source B τ x hx (by rw [he]; linarith)
        refine Or.inr ⟨firstBranch B τ x, ?_, (glue_first B τ x hs).symm⟩
        change 2 * ‖τ.value‖ ≤ ‖((firstBranch B τ x : τ.neck) : ℂ)‖ ∧ _
        rw [firstBranch_apply B τ x hs, he]
        have hlow := B.exterior_norm_first x hx
        rw [he] at hlow
        exact ⟨by linarith [τ.small], hn.le⟩
      · have hn : ‖w‖ < (1 / 2 : ℝ) := by simpa [Metric.mem_ball, dist_zero_right] using hw
        have ht := half_ball_subset B.second_disk hw
        have hx : (x : X) ∈ B.second.source := heq ▸ B.second.map_target ht
        have he : B.second x = w := by rw [← heq, B.second.right_inv ht]
        have hs := secondBranch_mem_source B τ x hx (by rw [he]; linarith)
        have hp : 0 < ‖w‖ := by have := B.exterior_norm_second x hx; rw [he] at this; linarith
        refine Or.inr ⟨secondBranch B τ x, ?_, (glue_second B τ x hs).symm⟩
        change 2 * ‖τ.value‖ ≤ ‖((secondBranch B τ x : τ.neck) : ℂ)‖ ∧ _
        rw [secondBranch_apply B τ x hs, he, norm_div]
        constructor
        · apply (le_div_iff₀ hp).mpr
          nlinarith [norm_nonneg τ.value]
        · apply (div_le_iff₀ hp).mpr
          have := B.exterior_norm_second x hx
          rw [he] at this
          nlinarith [τ.small]
  · by_cases hc : z ∈ neckCore τ
    · exact Or.inr ⟨z, hc, rfl⟩
    · have hout : ‖(z : ℂ)‖ < 2 * ‖τ.value‖ ∨ (1 / 2 : ℝ) < ‖(z : ℂ)‖ := by
        change ¬ (2 * ‖τ.value‖ ≤ ‖(z : ℂ)‖ ∧ ‖(z : ℂ)‖ ≤ 1 / 2) at hc
        exact (not_and_or.mp hc).imp lt_of_not_ge lt_of_not_ge
      rcases hout with hl | hr
      · have ht : τ.value / (z : ℂ) ∈ B.second.target := B.second_disk (by
          simpa [Metric.mem_closedBall, dist_zero_right] using (inverse_coordinate_lt_one τ z).le)
        have hh : (1 / 2 : ℝ) ≤ ‖τ.value / (z : ℂ)‖ := by
          rw [norm_div]
          apply (le_div_iff₀ (norm_pos_iff.mpr (neck_ne_zero τ z))).mpr
          linarith
        have hcore := second_outer_mem_core B (B.second.map_target ht)
          (by rw [B.second.right_inv ht]; exact hh)
        let x : B.exterior := ⟨B.second.symm (τ.value / (z : ℂ)), baseCore_subset_exterior B hcore⟩
        refine Or.inl ⟨x, hcore, ?_⟩
        apply (OpenGluing.left_eq_right (overlap B τ) _ _).mpr
        exact (overlap_graph B τ x z).mpr (Or.inr rfl)
      · have ht : (z : ℂ) ∈ B.first.target := B.first_disk (by
          simpa [Metric.mem_closedBall, dist_zero_right] using z.2.2.le)
        have hcore := first_outer_mem_core B (B.first.map_target ht)
          (by rw [B.first.right_inv ht]; exact hr.le)
        let x : B.exterior := ⟨B.first.symm (z : ℂ), baseCore_subset_exterior B hcore⟩
        refine Or.inl ⟨x, hcore, ?_⟩
        apply (OpenGluing.left_eq_right (overlap B τ) _ _).mpr
        exact (overlap_graph B τ x z).mpr (Or.inl rfl)

/-- Compactness of every constructed plumbing fiber over a compact base. -/
instance fiberCompact [CompactSpace X] (B : BaseCharts X) (τ : Parameter) : CompactSpace (Fiber B τ) := by
  apply isCompact_univ_iff.mp
  have hc := ((exteriorCore_compact B).image (exterior_openEmbedding B τ).continuous).union
    ((neckCore_compact τ).image (neck_openEmbedding B τ).continuous)
  have h : exteriorInclusion B τ '' exteriorCore B ∪ neckInclusion B τ '' neckCore τ = univ :=
    Set.eq_univ_of_forall (compact_core_cover B τ)
  rwa [h] at hc

end ArithCoh.Jorgenson.Degeneration.Plumbing
