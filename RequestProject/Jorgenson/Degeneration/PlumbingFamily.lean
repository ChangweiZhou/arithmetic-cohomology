module

public import RequestProject.Jorgenson.Degeneration.PlumbingGluing
public import Mathlib.Topology.OpenPartialHomeomorph.Constructions
public import Mathlib.Analysis.Complex.Basic

/-!
# The non-separating plumbing family: fixed base and actual gluing

The fixed input is a compact Hausdorff space with two disjoint coordinate
charts whose targets contain the closed unit disks. The fixed base
complement removes disks of radius 1/4. The neck is |τ| < |z| < 1;
the branch transitions are z₁ = z and z₂ = τ/z.

This file constructs Hausdorff quotient fibers, rather than assuming a
family. Compactness and the topological atlas are proved in the companion
files `PlumbingCompactness` and `PlumbingCharts`. Holomorphic compatibility,
the grafted metric, and its geodesic/length properties remain separate.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace

namespace ArithCoh.Jorgenson.Degeneration.Plumbing

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- Fixed coordinate data on the normalization. No varying surface is an input. -/
structure BaseCharts (X : Type*) [TopologicalSpace X] where
  first : OpenPartialHomeomorph X ℂ
  second : OpenPartialHomeomorph X ℂ
  first_disk : Metric.closedBall (0 : ℂ) 1 ⊆ first.target
  second_disk : Metric.closedBall (0 : ℂ) 1 ⊆ second.target
  disjoint : Disjoint first.source second.source

/-- The closed coordinate disk removed from each branch. -/
def deletedDisk (e : OpenPartialHomeomorph X ℂ) : Set X :=
  e.symm '' Metric.closedBall (0 : ℂ) (1 / 4)

omit [T2Space X] in
theorem quarter_disk_subset {e : OpenPartialHomeomorph X ℂ}
    (he : Metric.closedBall (0 : ℂ) 1 ⊆ e.target) :
    Metric.closedBall (0 : ℂ) (1 / 4) ⊆ e.target :=
  (Metric.closedBall_subset_closedBall (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans he

omit [T2Space X] in
theorem deletedDisk_compact (e : OpenPartialHomeomorph X ℂ)
    (he : Metric.closedBall (0 : ℂ) 1 ⊆ e.target) : IsCompact (deletedDisk e) :=
  (isCompact_closedBall (0 : ℂ) (1 / 4)).image_of_continuousOn
    (e.continuousOn_symm.mono (quarter_disk_subset he))

omit [T2Space X] in
theorem deletedDisk_subset_source (e : OpenPartialHomeomorph X ℂ)
    (he : Metric.closedBall (0 : ℂ) 1 ⊆ e.target) : deletedDisk e ⊆ e.source := by
  rintro x ⟨z, hz, rfl⟩
  exact e.map_target (quarter_disk_subset he hz)

/-- The fixed open complement of the two small coordinate disks. -/
def BaseCharts.exterior (B : BaseCharts X) : Opens X :=
  ⟨(deletedDisk B.first ∪ deletedDisk B.second)ᶜ,
    ((deletedDisk_compact B.first B.first_disk).isClosed.union
      (deletedDisk_compact B.second B.second_disk).isClosed).isOpen_compl⟩

theorem BaseCharts.exterior_norm_first (B : BaseCharts X) (x : B.exterior)
    (hx : (x : X) ∈ B.first.source) : (1 / 4 : ℝ) < ‖B.first x‖ := by
  by_contra h
  have hd : (x : X) ∈ deletedDisk B.first := by
    refine ⟨B.first x, ?_, B.first.left_inv hx⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using le_of_not_gt h
  exact x.2 (Or.inl hd)

theorem BaseCharts.exterior_norm_second (B : BaseCharts X) (x : B.exterior)
    (hx : (x : X) ∈ B.second.source) : (1 / 4 : ℝ) < ‖B.second x‖ := by
  by_contra h
  have hd : (x : X) ∈ deletedDisk B.second := by
    refine ⟨B.second x, ?_, B.second.left_inv hx⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using le_of_not_gt h
  exact x.2 (Or.inr hd)

theorem BaseCharts.first_outer_mem_exterior (B : BaseCharts X) {x : X}
    (hx : x ∈ B.first.source) (hr : (1 / 4 : ℝ) < ‖B.first x‖) : x ∈ B.exterior := by
  rintro (h | h)
  · rcases h with ⟨z, hz, heq⟩
    have hnorm : ‖z‖ ≤ (1 / 4 : ℝ) := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    rw [← heq, B.first.right_inv (quarter_disk_subset B.first_disk hz)] at hr
    linarith
  · exact Set.disjoint_left.mp B.disjoint hx
      (deletedDisk_subset_source B.second B.second_disk h)

theorem BaseCharts.exterior_nonempty (B : BaseCharts X) : Nonempty B.exterior := by
  have hz : (3 / 4 : ℂ) ∈ B.first.target := by
    apply B.first_disk
    norm_num [Metric.mem_closedBall, dist_zero_right]
  refine ⟨⟨B.first.symm (3 / 4), B.first_outer_mem_exterior (B.first.map_target hz) ?_⟩⟩
  rw [B.first.right_inv hz]
  norm_num

/-- Plumbing parameters small enough to leave disjoint end overlaps. -/
structure Parameter where
  value : ℂ
  nonzero : value ≠ 0
  small : ‖value‖ < 1 / 16

/-- The common annular neck, in the first coordinate. -/
def Parameter.neck (τ : Parameter) : Opens ℂ :=
  ⟨{z | ‖τ.value‖ < ‖z‖ ∧ ‖z‖ < 1},
    (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)⟩

theorem Parameter.neck_nonempty (τ : Parameter) : Nonempty τ.neck := by
  refine ⟨⟨(1 / 2 : ℂ), ?_⟩⟩
  change ‖τ.value‖ < ‖(1 / 2 : ℂ)‖ ∧ ‖(1 / 2 : ℂ)‖ < 1
  norm_num
  linarith [τ.small]

/-- The actual plumbing transition z₂ = τ/z₁ on punctured coordinate planes. -/
def Parameter.swap (τ : Parameter) : OpenPartialHomeomorph ℂ ℂ where
  toFun z := τ.value / z
  invFun z := τ.value / z
  source := {z | z ≠ 0}
  target := {z | z ≠ 0}
  map_source' z hz := div_ne_zero τ.nonzero hz
  map_target' z hz := div_ne_zero τ.nonzero hz
  left_inv' z hz := by field_simp [τ.nonzero, hz]
  right_inv' z hz := by field_simp [τ.nonzero, hz]
  open_source := isOpen_ne
  open_target := isOpen_ne
  continuousOn_toFun := continuousOn_const.div continuousOn_id (fun z hz => hz)
  continuousOn_invFun := continuousOn_const.div continuousOn_id (fun z hz => hz)

/-- Restrict a base chart to the open coordinate disk of radius one. -/
def cappedChart (e : OpenPartialHomeomorph X ℂ) : OpenPartialHomeomorph X ℂ :=
  e.restrOpen (e.source ∩ e ⁻¹' Metric.ball 0 1)
    (e.isOpen_inter_preimage Metric.isOpen_ball)

/-- First branch embedding into the neck; the fixed exterior is its domain type. -/
def firstBranch (B : BaseCharts X) (τ : Parameter) :
    OpenPartialHomeomorph B.exterior τ.neck :=
  ((cappedChart B.first).subtypeRestr B.exterior_nonempty).trans
    (τ.neck.openPartialHomeomorphSubtypeCoe τ.neck_nonempty).symm

/-- Second branch uses exactly z = τ/z₂. -/
def secondBranch (B : BaseCharts X) (τ : Parameter) :
    OpenPartialHomeomorph B.exterior τ.neck :=
  (((cappedChart B.second).subtypeRestr B.exterior_nonempty).trans τ.swap).trans
    (τ.neck.openPartialHomeomorphSubtypeCoe τ.neck_nonempty).symm

theorem firstBranch_source (B : BaseCharts X) (τ : Parameter) (x : B.exterior)
    (hx : x ∈ (firstBranch B τ).source) :
    (x : X) ∈ B.first.source ∧ ‖B.first x‖ < 1 := by
  have h := hx.1
  simp only [OpenPartialHomeomorph.symm_target, OpenPartialHomeomorph.subtypeRestr_source,
    cappedChart, OpenPartialHomeomorph.restrOpen_source, Set.mem_preimage] at h
  exact ⟨h.1, by simpa [Metric.mem_ball, dist_zero_right] using h.2.2⟩

theorem secondBranch_source (B : BaseCharts X) (τ : Parameter) (x : B.exterior)
    (hx : x ∈ (secondBranch B τ).source) :
    (x : X) ∈ B.second.source ∧ ‖B.second x‖ < 1 := by
  have h := hx.1.1
  simp only [OpenPartialHomeomorph.symm_target, OpenPartialHomeomorph.subtypeRestr_source,
    cappedChart, OpenPartialHomeomorph.restrOpen_source, Set.mem_preimage] at h
  exact ⟨h.1, by simpa [Metric.mem_ball, dist_zero_right] using h.2.2⟩

theorem firstBranch_apply (B : BaseCharts X) (τ : Parameter) (x : B.exterior)
    (hx : x ∈ (firstBranch B τ).source) :
    ((firstBranch B τ x : τ.neck) : ℂ) = B.first x := by
  exact (τ.neck.openPartialHomeomorphSubtypeCoe τ.neck_nonempty).right_inv hx.2

theorem secondBranch_apply (B : BaseCharts X) (τ : Parameter) (x : B.exterior)
    (hx : x ∈ (secondBranch B τ).source) :
    ((secondBranch B τ x : τ.neck) : ℂ) = τ.value / B.second x := by
  exact (τ.neck.openPartialHomeomorphSubtypeCoe τ.neck_nonempty).right_inv hx.2

theorem branch_sources_disjoint (B : BaseCharts X) (τ : Parameter) :
    Disjoint (firstBranch B τ).source (secondBranch B τ).source := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  exact Set.disjoint_left.mp B.disjoint (firstBranch_source B τ x hx).1
    (secondBranch_source B τ x hy).1

theorem firstBranch_target_norm (B : BaseCharts X) (τ : Parameter) (z : τ.neck)
    (hz : z ∈ (firstBranch B τ).target) : (1 / 4 : ℝ) < ‖(z : ℂ)‖ := by
  obtain ⟨x, hx, rfl⟩ := (firstBranch B τ).image_source_eq_target.symm ▸ hz
  rw [firstBranch_apply B τ x hx]
  exact B.exterior_norm_first x (firstBranch_source B τ x hx).1

theorem secondBranch_target_norm (B : BaseCharts X) (τ : Parameter) (z : τ.neck)
    (hz : z ∈ (secondBranch B τ).target) : ‖(z : ℂ)‖ < (1 / 4 : ℝ) := by
  obtain ⟨x, hx, rfl⟩ := (secondBranch B τ).image_source_eq_target.symm ▸ hz
  rw [secondBranch_apply B τ x hx, norm_div]
  have hr := B.exterior_norm_second x (secondBranch_source B τ x hx).1
  apply (div_lt_iff₀ (by linarith : 0 < ‖B.second x‖)).mpr
  nlinarith [τ.small]

theorem branch_targets_disjoint (B : BaseCharts X) (τ : Parameter) :
    Disjoint (firstBranch B τ).target (secondBranch B τ).target := by
  apply Set.disjoint_left.mpr
  intro z hz hz'
  linarith [firstBranch_target_norm B τ z hz, secondBranch_target_norm B τ z hz']

theorem firstBranch_mem_source (B : BaseCharts X) (τ : Parameter) (x : B.exterior)
    (hx : (x : X) ∈ B.first.source) (hr : ‖B.first x‖ < 1) :
    x ∈ (firstBranch B τ).source := by
  have hcap : x ∈ ((cappedChart B.first).subtypeRestr B.exterior_nonempty).source := by
    simp only [OpenPartialHomeomorph.subtypeRestr_source, cappedChart,
      OpenPartialHomeomorph.restrOpen_source, Set.mem_preimage, Set.mem_inter_iff]
    exact ⟨hx, hx, by simpa [Metric.mem_ball, dist_zero_right] using hr⟩
  rw [firstBranch, OpenPartialHomeomorph.trans_source]
  refine ⟨hcap, ?_⟩
  simp only [OpenPartialHomeomorph.symm_source, Opens.openPartialHomeomorphSubtypeCoe_target]
  change ‖τ.value‖ < ‖B.first x‖ ∧ ‖B.first x‖ < 1
  exact ⟨by linarith [B.exterior_norm_first x hx, τ.small], hr⟩

theorem secondBranch_mem_source (B : BaseCharts X) (τ : Parameter) (x : B.exterior)
    (hx : (x : X) ∈ B.second.source) (hr : ‖B.second x‖ < 1) :
    x ∈ (secondBranch B τ).source := by
  have hpos : 0 < ‖B.second x‖ := by linarith [B.exterior_norm_second x hx]
  have hcap : x ∈ ((cappedChart B.second).subtypeRestr B.exterior_nonempty).source := by
    simp only [OpenPartialHomeomorph.subtypeRestr_source, cappedChart,
      OpenPartialHomeomorph.restrOpen_source, Set.mem_preimage, Set.mem_inter_iff]
    exact ⟨hx, hx, by simpa [Metric.mem_ball, dist_zero_right] using hr⟩
  rw [secondBranch, OpenPartialHomeomorph.trans_source]
  refine ⟨?_, ?_⟩
  · rw [OpenPartialHomeomorph.trans_source]
    exact ⟨hcap, norm_pos_iff.mp hpos⟩
  · simp only [OpenPartialHomeomorph.symm_source, Opens.openPartialHomeomorphSubtypeCoe_target]
    change ‖τ.value‖ < ‖τ.value / B.second x‖ ∧ ‖τ.value / B.second x‖ < 1
    rw [norm_div]
    constructor
    · apply (lt_div_iff₀ hpos).mpr
      nlinarith [norm_pos_iff.mpr τ.nonzero]
    · apply (div_lt_iff₀ hpos).mpr
      linarith [B.exterior_norm_second x hx, τ.small]

/-- The two actual branch identifications, combined on their disjoint overlaps. -/
def overlap (B : BaseCharts X) (τ : Parameter) :
    OpenPartialHomeomorph B.exterior τ.neck := by
  classical
  exact (firstBranch B τ).disjointUnion (secondBranch B τ)
    (branch_sources_disjoint B τ) (branch_targets_disjoint B τ)

/-- The plumbing fiber is constructed as a quotient of the fixed exterior and
annular neck. It is not a field supplied by a family datum. -/
def Fiber (B : BaseCharts X) (τ : Parameter) : Type _ := OpenGluing.Space (overlap B τ)

instance fiberTopology (B : BaseCharts X) (τ : Parameter) : TopologicalSpace (Fiber B τ) :=
  inferInstanceAs (TopologicalSpace (OpenGluing.Space (overlap B τ)))

/-- The unchanged base complement as an open subset of the varying fiber. -/
def exteriorInclusion (B : BaseCharts X) (τ : Parameter) : B.exterior → Fiber B τ :=
  OpenGluing.left (overlap B τ)

/-- The common neck is an actual open subset of the varying fiber. -/
def neckInclusion (B : BaseCharts X) (τ : Parameter) : τ.neck → Fiber B τ :=
  OpenGluing.right (overlap B τ)

theorem exterior_openEmbedding (B : BaseCharts X) (τ : Parameter) :
    IsOpenEmbedding (exteriorInclusion B τ) := OpenGluing.left_openEmbedding _

theorem neck_openEmbedding (B : BaseCharts X) (τ : Parameter) :
    IsOpenEmbedding (neckInclusion B τ) := OpenGluing.right_openEmbedding _

theorem fiber_cover (B : BaseCharts X) (τ : Parameter) (p : Fiber B τ) :
    (∃ x, exteriorInclusion B τ x = p) ∨ ∃ z, neckInclusion B τ z = p :=
  OpenGluing.cover _ p

theorem overlap_source (B : BaseCharts X) (τ : Parameter) :
    (overlap B τ).source = (firstBranch B τ).source ∪ (secondBranch B τ).source := rfl

theorem overlap_first (B : BaseCharts X) (τ : Parameter) (x : B.exterior)
    (hx : x ∈ (firstBranch B τ).source) : overlap B τ x = firstBranch B τ x := by
  classical
  change (if x ∈ (firstBranch B τ).source then firstBranch B τ x else secondBranch B τ x) = _
  exact if_pos hx

theorem overlap_second (B : BaseCharts X) (τ : Parameter) (x : B.exterior)
    (hx : x ∈ (secondBranch B τ).source) : overlap B τ x = secondBranch B τ x := by
  classical
  change (if x ∈ (firstBranch B τ).source then firstBranch B τ x else secondBranch B τ x) = _
  exact if_neg (fun h => Set.disjoint_left.mp (branch_sources_disjoint B τ) h hx)

omit [T2Space X] in
/-- The first inverse branch is continuous on the whole neck. -/
theorem first_inverse_continuous (B : BaseCharts X) (τ : Parameter) :
    Continuous (fun z : τ.neck => B.first.symm (z : ℂ)) := by
  apply B.first.continuousOn_symm.comp_continuous continuous_subtype_val
  intro z
  exact B.first_disk (by simpa [Metric.mem_closedBall, dist_zero_right] using z.2.2.le)

theorem neck_ne_zero (τ : Parameter) (z : τ.neck) : (z : ℂ) ≠ 0 :=
  norm_pos_iff.mp ((norm_nonneg τ.value).trans_lt z.2.1)

theorem inverse_coordinate_lt_one (τ : Parameter) (z : τ.neck) : ‖τ.value / (z : ℂ)‖ < 1 := by
  rw [norm_div]
  exact (div_lt_one (norm_pos_iff.mpr (neck_ne_zero τ z))).mpr z.2.1

omit [T2Space X] in
/-- The second inverse branch is also continuous on the whole neck. -/
theorem second_inverse_continuous (B : BaseCharts X) (τ : Parameter) :
    Continuous (fun z : τ.neck => B.second.symm (τ.value / (z : ℂ))) := by
  apply B.second.continuousOn_symm.comp_continuous
    (continuous_const.div continuous_subtype_val (neck_ne_zero τ))
  intro z
  exact B.second_disk (by simpa [Metric.mem_closedBall, dist_zero_right] using
    (inverse_coordinate_lt_one τ z).le)

theorem first_graph (B : BaseCharts X) (τ : Parameter) (x : B.exterior) (z : τ.neck) :
    (x ∈ (firstBranch B τ).source ∧ firstBranch B τ x = z) ↔
      (x : X) = B.first.symm (z : ℂ) := by
  constructor
  · rintro ⟨hx, heq⟩
    have he : B.first x = (z : ℂ) := by
      rw [← firstBranch_apply B τ x hx, heq]
    rw [← he, B.first.left_inv (firstBranch_source B τ x hx).1]
  · intro heq
    have hz : (z : ℂ) ∈ B.first.target :=
      B.first_disk (by simpa [Metric.mem_closedBall, dist_zero_right] using z.2.2.le)
    have hx : (x : X) ∈ B.first.source := heq ▸ B.first.map_target hz
    have he : B.first x = (z : ℂ) := by rw [heq, B.first.right_inv hz]
    have hs := firstBranch_mem_source B τ x hx (he ▸ z.2.2)
    refine ⟨hs, Subtype.ext ?_⟩
    rw [firstBranch_apply B τ x hs, he]

theorem second_graph (B : BaseCharts X) (τ : Parameter) (x : B.exterior) (z : τ.neck) :
    (x ∈ (secondBranch B τ).source ∧ secondBranch B τ x = z) ↔
      (x : X) = B.second.symm (τ.value / (z : ℂ)) := by
  have hz0 := neck_ne_zero τ z
  constructor
  · rintro ⟨hx, heq⟩
    have he : τ.value / B.second x = (z : ℂ) := by
      rw [← secondBranch_apply B τ x hx, heq]
    have hn : B.second x ≠ 0 := norm_pos_iff.mp (by
      linarith [B.exterior_norm_second x (secondBranch_source B τ x hx).1])
    have hi : B.second x = τ.value / (z : ℂ) := by rw [← he]; field_simp [τ.nonzero]
    rw [← hi, B.second.left_inv (secondBranch_source B τ x hx).1]
  · intro heq
    have hz : τ.value / (z : ℂ) ∈ B.second.target :=
      B.second_disk (by simpa [Metric.mem_closedBall, dist_zero_right] using
        (inverse_coordinate_lt_one τ z).le)
    have hx : (x : X) ∈ B.second.source := heq ▸ B.second.map_target hz
    have he : B.second x = τ.value / (z : ℂ) := by rw [heq, B.second.right_inv hz]
    have hs := secondBranch_mem_source B τ x hx (he ▸ inverse_coordinate_lt_one τ z)
    refine ⟨hs, Subtype.ext ?_⟩
    rw [secondBranch_apply B τ x hs, he]
    field_simp [τ.nonzero]

theorem overlap_graph (B : BaseCharts X) (τ : Parameter) (x : B.exterior) (z : τ.neck) :
    (x ∈ (overlap B τ).source ∧ overlap B τ x = z) ↔
      (x : X) = B.first.symm (z : ℂ) ∨ (x : X) = B.second.symm (τ.value / (z : ℂ)) := by
  rw [overlap_source]
  constructor
  · rintro ⟨hx | hx, heq⟩
    · exact Or.inl ((first_graph B τ x z).mp ⟨hx, by rwa [overlap_first B τ x hx] at heq⟩)
    · exact Or.inr ((second_graph B τ x z).mp ⟨hx, by rwa [overlap_second B τ x hx] at heq⟩)
  · rintro (h | h)
    · obtain ⟨hx, heq⟩ := (first_graph B τ x z).mpr h
      exact ⟨Or.inl hx, (overlap_first B τ x hx).trans heq⟩
    · obtain ⟨hx, heq⟩ := (second_graph B τ x z).mpr h
      exact ⟨Or.inr hx, (overlap_second B τ x hx).trans heq⟩

theorem overlap_graph_closed (B : BaseCharts X) (τ : Parameter) :
    IsClosed {p : B.exterior × τ.neck | p.1 ∈ (overlap B τ).source ∧ overlap B τ p.1 = p.2} := by
  have hc : Continuous (fun p : B.exterior × τ.neck => (p.1 : X)) :=
    continuous_subtype_val.comp continuous_fst
  have h1 := isClosed_eq hc ((first_inverse_continuous B τ).comp continuous_snd)
  have h2 := isClosed_eq hc ((second_inverse_continuous B τ).comp continuous_snd)
  convert h1.union h2 using 1
  ext p
  exact overlap_graph B τ p.1 p.2

/-- Separation of the plumbing fiber is a theorem of the constructed overlap. -/
instance fiberHausdorff (B : BaseCharts X) (τ : Parameter) : T2Space (Fiber B τ) :=
  OpenGluing.hausdorff (overlap B τ) (overlap_graph_closed B τ)

end ArithCoh.Jorgenson.Degeneration.Plumbing
