module

public import RequestProject.Jorgenson.Surface.ZetaZeroGenusCurvatureLaw
public import RequestProject.Jorgenson.Degeneration.GeometricPairOneNode

/-!
# Locality of the heat constant term under plumbing

For the plumbing fibre `Fiber B τ` (grafted metric) and its base `X` (background metric `A`),
the area-log heat coefficient `∑ ∫ ρ Δ_eucl log A` of the fibre equals that of the base plus a
correction which only involves the plumbing parameter `τ` and the background metric `A` **on
the two marked unit disks** (`plumbing_areaLog_locality`):

  areaLog(fibre) = areaLog(base) + N(τ, A₁, A₂) − D(A₁) − D(A₂),

where `A₁ = A_{B.first}`, `A₂ = A_{B.second}`, `N` is the neck curvature term and `D` the disk
curvature term (`neckCurvatureTerm`, `diskCurvatureTerm`), both explicit integrals of a fixed
radial cutoff `eta` against `Δ_eucl log` of the local metric.

The proof uses the partition independence of the curvature family integral
(`ZetaZeroGenusCurvatureLaw`) and two explicit weight families built from the base partition:
on the base, `{(1 − η₁ − η₂) ρₖ} ∪ {η₁, η₂}`; on the fibre, `{(1 − η₁ − η₂) ρₖ}` on the exterior
charts and `η(z) η(τ/z)` on the neck chart.
-/

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory Function
open scoped ContDiff

set_option linter.unusedSectionVars false

namespace ArithCoh.Archimedean.AtlasPort.ZetaZeroGenus

open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.Conformal ArithCoh.Archimedean.AtlasPort.AtlasIndependence
open ArithCoh.Jorgenson

/-! ### The radial cutoff -/

/-- `1` on `[0, 5/8]`, `0` on `[7/8, ∞)`, linear in between. -/
def cutProfile (t : ℝ) : ℝ := max 0 (min 1 ((7 / 8 - t) * 4))

/-- The fixed radial cutoff on the coordinate disks. -/
def eta (z : ℂ) : ℝ := cutProfile ‖z‖

theorem eta_continuous : Continuous eta := by
  unfold eta cutProfile
  fun_prop

theorem eta_eq_one {z : ℂ} (hz : ‖z‖ ≤ 5 / 8) : eta z = 1 := by
  unfold eta cutProfile
  rw [min_eq_left (by linarith), max_eq_right (by norm_num)]

theorem eta_eq_zero {z : ℂ} (hz : 7 / 8 ≤ ‖z‖) : eta z = 0 := by
  unfold eta cutProfile
  rw [max_eq_left]
  exact (min_le_right _ _).trans (by linarith)

theorem norm_lt_of_eta_ne_zero {z : ℂ} (hz : eta z ≠ 0) : ‖z‖ < 7 / 8 := by
  by_contra h
  exact hz (eta_eq_zero (not_lt.mp h))

/-! ### Extension by zero along an open embedding -/

theorem continuous_extend_zero {U Y : Type*} [TopologicalSpace U] [TopologicalSpace Y]
    [T2Space Y] {e : U → Y} (he : IsOpenEmbedding e) {f : U → ℝ} (hf : Continuous f)
    (hs : HasCompactSupport f) : Continuous (extend e f 0) :=
  continuous_of_tsupport fun y hy => by
    obtain ⟨u, -, rfl⟩ := hs.tsupport_extend_zero_subset he.continuous hy
    rw [← he.continuousAt_iff]
    have : extend e f 0 ∘ e = f := funext fun v => he.injective.extend_apply f 0 v
    rw [this]
    exact hf.continuousAt

theorem extend_zero_apply {U Y : Type*} {e : U → Y} (he : Injective e) (f : U → ℝ) (u : U) :
    extend e f 0 (e u) = f u := he.extend_apply f 0 u

theorem extend_zero_of_not_mem {U Y : Type*} {e : U → Y} (f : U → ℝ) {y : Y}
    (hy : y ∉ range e) : extend e f 0 y = 0 := by
  rw [extend_apply' f (0 : Y → ℝ) y (fun ⟨u, hu⟩ => hy ⟨u, hu⟩)]
  rfl

/-- Compactness in an open subtype from compactness in the ambient space. -/
theorem hasCompactSupport_of_subset {U Y : Type*} [TopologicalSpace U] [TopologicalSpace Y]
    [T2Space U] {e : U → Y} (he : IsOpenEmbedding e) {f : U → ℝ} {C : Set Y}
    (hC : IsCompact C) (hCe : C ⊆ range e) (hf : ∀ u, f u ≠ 0 → e u ∈ C) : HasCompactSupport f :=
  HasCompactSupport.intro (he.isInducing.isCompact_preimage' hC hCe)
    (fun u hu => by_contra fun h => hu (hf u h))

/-! ### The disk cutoffs on the base -/

section Disk

variable {X : Type} [TopologicalSpace X] [T2Space X]

/-- `η(e x)` on the source of `e`, extended by zero. -/
def diskCut (e : OpenPartialHomeomorph X ℂ) : X → ℝ :=
  extend (Subtype.val : e.source → X) (fun x => eta (e x)) 0

theorem diskCut_of_mem {e : OpenPartialHomeomorph X ℂ} {x : X} (hx : x ∈ e.source) :
    diskCut e x = eta (e x) :=
  extend_zero_apply Subtype.val_injective (fun x : e.source => eta (e x)) ⟨x, hx⟩

theorem diskCut_of_not_mem {e : OpenPartialHomeomorph X ℂ} {x : X} (hx : x ∉ e.source) :
    diskCut e x = 0 :=
  extend_zero_of_not_mem _ (by simpa using hx)

theorem diskCut_hasCompactSupport (e : OpenPartialHomeomorph X ℂ)
    (he : Metric.closedBall (0 : ℂ) 1 ⊆ e.target) :
    HasCompactSupport (fun x : e.source => eta (e x)) := by
  have hball : Metric.closedBall (0 : ℂ) (7 / 8) ⊆ e.target :=
    (Metric.closedBall_subset_closedBall (by norm_num)).trans he
  refine hasCompactSupport_of_subset e.open_source.isOpenEmbedding_subtypeVal
    ((isCompact_closedBall (0 : ℂ) (7 / 8)).image_of_continuousOn
      (e.continuousOn_symm.mono hball)) ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨⟨e.symm z, e.map_target (hball hz)⟩, rfl⟩
  · intro x hx
    refine ⟨e x, ?_, e.left_inv x.2⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using (norm_lt_of_eta_ne_zero hx).le

theorem diskCut_continuous (e : OpenPartialHomeomorph X ℂ)
    (he : Metric.closedBall (0 : ℂ) 1 ⊆ e.target) : Continuous (diskCut e) :=
  continuous_extend_zero e.open_source.isOpenEmbedding_subtypeVal
    (eta_continuous.comp (e.continuousOn.comp_continuous continuous_subtype_val
      (fun x => x.2))) (diskCut_hasCompactSupport e he)

theorem diskCut_tsupport (e : OpenPartialHomeomorph X ℂ)
    (he : Metric.closedBall (0 : ℂ) 1 ⊆ e.target) : tsupport (diskCut e) ⊆ e.source := by
  refine ((diskCut_hasCompactSupport e he).tsupport_extend_zero_subset
    continuous_subtype_val).trans ?_
  rintro _ ⟨x, -, rfl⟩
  exact x.2

theorem diskCut_eq_one {e : OpenPartialHomeomorph X ℂ} {x : X} (hx : x ∈ e.source)
    (hr : ‖e x‖ ≤ 5 / 8) : diskCut e x = 1 := by
  rw [diskCut_of_mem hx, eta_eq_one hr]

theorem diskCut_eq_zero_of_norm {e : OpenPartialHomeomorph X ℂ} {x : X}
    (hr : x ∈ e.source → 1 ≤ ‖e x‖) : diskCut e x = 0 := by
  by_cases hx : x ∈ e.source
  · rw [diskCut_of_mem hx, eta_eq_zero (by linarith [hr hx])]
  · exact diskCut_of_not_mem hx

/-- The disk cutoff read in its own chart. -/
theorem diskCut_symm {e : OpenPartialHomeomorph X ℂ} {z : ℂ} (hz : z ∈ e.target) :
    diskCut e (e.symm z) = eta z := by
  rw [diskCut_of_mem (e.map_target hz), e.right_inv hz]

end Disk

theorem tsupport_comp_val_subset {Y : Type*} [TopologicalSpace Y] {U : Set Y} (g : Y → ℝ) :
    tsupport (fun u : U => g u) ⊆ Subtype.val ⁻¹' tsupport g :=
  closure_minimal (fun _ hu => subset_tsupport g hu)
    ((isClosed_tsupport g).preimage continuous_subtype_val)

/-! ### The bump `1 − η₁ − η₂` on the base -/

section Bump

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X] (B : BaseCharts X)

/-- `1 − η₁ − η₂`: vanishes near the two half disks. -/
def bump (x : X) : ℝ := 1 - diskCut B.first x - diskCut B.second x

theorem bump_continuous : Continuous (bump B) :=
  (continuous_const.sub (diskCut_continuous _ B.first_disk)).sub
    (diskCut_continuous _ B.second_disk)

theorem bump_eq_zero_first {x : X} (hx : x ∈ B.first.source) (hr : ‖B.first x‖ < 5 / 8) :
    bump B x = 0 := by
  have h2 : x ∉ B.second.source := fun h => Set.disjoint_left.mp B.disjoint hx h
  simp [bump, diskCut_eq_one hx hr.le, diskCut_of_not_mem h2]

theorem bump_eq_zero_second {x : X} (hx : x ∈ B.second.source) (hr : ‖B.second x‖ < 5 / 8) :
    bump B x = 0 := by
  have h1 : x ∉ B.first.source := fun h => Set.disjoint_left.mp B.disjoint h hx
  simp [bump, diskCut_eq_one hx hr.le, diskCut_of_not_mem h1]

/-- The open set where the bump vanishes. -/
def bumpZeroSet : Set X :=
  (B.first.source ∩ B.first ⁻¹' Metric.ball 0 (5 / 8)) ∪
    (B.second.source ∩ B.second ⁻¹' Metric.ball 0 (5 / 8))

theorem bumpZeroSet_isOpen : IsOpen (bumpZeroSet B) :=
  (B.first.isOpen_inter_preimage Metric.isOpen_ball).union
    (B.second.isOpen_inter_preimage Metric.isOpen_ball)

theorem bump_eq_zero_of_mem {x : X} (hx : x ∈ bumpZeroSet B) : bump B x = 0 := by
  rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact bump_eq_zero_first B h1 (by simpa [Metric.mem_ball, dist_zero_right] using h2)
  · exact bump_eq_zero_second B h1 (by simpa [Metric.mem_ball, dist_zero_right] using h2)

theorem not_metricExterior_mem_bumpZeroSet {x : X} (hx : x ∉ B.metricExterior) :
    x ∈ bumpZeroSet B := by
  have hu : x ∈ halfDeletedDisk B.first ∪ halfDeletedDisk B.second := not_not.mp hx
  rcases hu with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
  · have hn : ‖w‖ ≤ (1 / 2 : ℝ) := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
    have ht := half_disk_subset B.first_disk hw
    refine Or.inl ⟨B.first.map_target ht, ?_⟩
    simp only [Set.mem_preimage, B.first.right_inv ht, Metric.mem_ball, dist_zero_right]
    linarith
  · have hn : ‖w‖ ≤ (1 / 2 : ℝ) := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
    have ht := half_disk_subset B.second_disk hw
    refine Or.inr ⟨B.second.map_target ht, ?_⟩
    simp only [Set.mem_preimage, B.second.right_inv ht, Metric.mem_ball, dist_zero_right]
    linarith

theorem bump_eq_zero_of_not_metricExterior {x : X} (hx : x ∉ B.metricExterior) :
    bump B x = 0 := bump_eq_zero_of_mem B (not_metricExterior_mem_bumpZeroSet B hx)

theorem bump_tsupport : tsupport (bump B) ⊆ B.metricExterior := by
  have h : tsupport (bump B) ⊆ (bumpZeroSet B)ᶜ :=
    closure_minimal (fun x hx hz => hx (bump_eq_zero_of_mem B hz))
      (bumpZeroSet_isOpen B).isClosed_compl
  exact fun x hx => by_contra fun h' => h hx (not_metricExterior_mem_bumpZeroSet B h')

end Bump

/-! ### The two weight families -/

section Families

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  (B : BaseCharts X) (τ : Parameter) (S : ArithCoh.Jorgenson.Surface.FiniteHolAtlas X)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
  (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))
  (P : ComplexFibreFiniteFramePartition (CitedInputs.baseLineAtlas S hcharts A))
  (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)

/-- The base family `{(1 − η₁ − η₂) ρₖ} ∪ {η₁ (chart e₁), η₂ (chart e₂)}`. -/
def baseFamily : ChartWeightFamily (CitedInputs.baseLineAtlas S hcharts A) where
  K := P.frames ⊕ Bool
  chart := Sum.elim Subtype.val (fun b => cond b e₂ e₁)
  weight := Sum.elim (fun k x => bump B x * P.weight k x)
    (fun b => cond b (diskCut B.second) (diskCut B.first))
  continuous := by
    rintro (k | (_ | _))
    · exact (bump_continuous B).mul (partitionWeight_continuous _ P k)
    · exact diskCut_continuous _ B.first_disk
    · exact diskCut_continuous _ B.second_disk
  sum_one p := by
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_bool, cond_true,
      cond_false]
    rw [← Finset.mul_sum, P.sum_one]
    unfold bump
    ring
  support := by
    rintro (k | (_ | _))
    · exact (tsupport_mul_subset_right).trans (P.support k)
    · change tsupport (diskCut B.first) ⊆ (S.chart e₁).source
      rw [he₁]; exact diskCut_tsupport _ B.first_disk
    · change tsupport (diskCut B.second) ⊆ (S.chart e₂).source
      rw [he₂]; exact diskCut_tsupport _ B.second_disk

/-- The exterior weight of the fibre family: `(1 − η₁ − η₂) ρₖ` on the metric exterior. -/
def extWeight (k : P.frames) : Fiber B τ → ℝ :=
  extend (metricExteriorInclusion B τ) (fun x : B.metricExterior => bump B x * P.weight k x) 0

/-- The neck weight of the fibre family: `η(z) η(τ/z)`. -/
def neckWeight : Fiber B τ → ℝ :=
  extend (neckInclusion B τ) (fun z : τ.neck => eta z * eta (τ.value / z)) 0

theorem extWeight_hasCompactSupport (k : P.frames) :
    HasCompactSupport (fun x : B.metricExterior => bump B x * P.weight k x) := by
  refine hasCompactSupport_of_subset B.metricExterior.isOpen.isOpenEmbedding_subtypeVal
    (isClosed_tsupport (fun x => bump B x * P.weight k x)).isCompact ?_ ?_
  · intro x hx
    exact ⟨⟨x, bump_tsupport B (tsupport_mul_subset_left hx)⟩, rfl⟩
  · intro x hx
    exact subset_tsupport _ hx

theorem extWeight_continuous (k : P.frames) : Continuous (extWeight B τ S hcharts A P k) :=
  continuous_extend_zero (metricExterior_openEmbedding B τ)
    (((bump_continuous B).mul (partitionWeight_continuous _ P k)).comp continuous_subtype_val)
    (extWeight_hasCompactSupport B S hcharts A P k)

theorem neckWeight_hasCompactSupport :
    HasCompactSupport (fun z : τ.neck => eta z * eta (τ.value / z)) := by
  have hτ : 0 < ‖τ.value‖ := norm_pos_iff.mpr τ.nonzero
  refine hasCompactSupport_of_subset τ.neck.isOpen.isOpenEmbedding_subtypeVal
    ((isCompact_closedBall (0 : ℂ) (7 / 8)).inter_right
      (isClosed_le continuous_const continuous_norm :
        IsClosed {z : ℂ | 8 / 7 * ‖τ.value‖ ≤ ‖z‖})) ?_ ?_
  · rintro z ⟨hz1, hz2⟩
    have hn : ‖z‖ ≤ 7 / 8 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz1
    have hz2' : 8 / 7 * ‖τ.value‖ ≤ ‖z‖ := hz2
    exact ⟨⟨z, by change ‖τ.value‖ < ‖z‖ ∧ ‖z‖ < 1; constructor <;> linarith⟩, rfl⟩
  · intro z hz
    have h1 : eta z ≠ 0 := left_ne_zero_of_mul hz
    have h2 : eta (τ.value / z) ≠ 0 := right_ne_zero_of_mul hz
    have hz0 : 0 < ‖(z : ℂ)‖ := norm_pos_iff.mpr (neck_ne_zero τ z)
    have n1 := norm_lt_of_eta_ne_zero h1
    have n2 := norm_lt_of_eta_ne_zero h2
    rw [norm_div, div_lt_iff₀ hz0] at n2
    refine ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using n1.le, ?_⟩
    change 8 / 7 * ‖τ.value‖ ≤ ‖(z : ℂ)‖
    linarith

theorem neckWeight_continuous : Continuous (neckWeight B τ) :=
  continuous_extend_zero (neck_openEmbedding B τ)
    ((eta_continuous.comp continuous_subtype_val).mul
      (eta_continuous.comp (continuous_const.div continuous_subtype_val (neck_ne_zero τ))))
    (neckWeight_hasCompactSupport τ)

/-! #### Values of the fibre weights -/

theorem extWeight_exterior (k : P.frames) (x : B.exterior) :
    extWeight B τ S hcharts A P k (exteriorInclusion B τ x) = bump B x * P.weight k x := by
  by_cases hx : (x : X) ∈ B.metricExterior
  · have hp : exteriorInclusion B τ x = metricExteriorInclusion B τ ⟨x, hx⟩ := rfl
    rw [hp, extWeight, extend_zero_apply (metricExterior_openEmbedding B τ).injective]
  · rw [extWeight, extend_zero_of_not_mem, bump_eq_zero_of_not_metricExterior B hx, zero_mul]
    rintro ⟨y, hy⟩
    have := (exterior_openEmbedding B τ).injective hy
    apply hx
    rw [← this]
    exact y.2

theorem extWeight_of_not_mem (k : P.frames) {p : Fiber B τ}
    (hp : p ∉ range (exteriorInclusion B τ)) : extWeight B τ S hcharts A P k p = 0 := by
  rw [extWeight, extend_zero_of_not_mem]
  rintro ⟨y, rfl⟩
  exact hp ⟨_, rfl⟩

theorem eta_swap_eq_one_of_quarter {w : ℂ} (hw : (1 / 4 : ℝ) < ‖w‖) : eta (τ.value / w) = 1 := by
  apply eta_eq_one
  have hw0 : 0 < ‖w‖ := by linarith
  rw [norm_div, div_le_iff₀ hw0]
  nlinarith [τ.small]

theorem neckWeight_exterior (x : B.exterior) :
    neckWeight B τ (exteriorInclusion B τ x) = diskCut B.first x + diskCut B.second x := by
  by_cases h1 : x ∈ (firstBranch B τ).source
  · have hs := (firstBranch_source B τ x h1).1
    have h2 : (x : X) ∉ B.second.source := fun h => Set.disjoint_left.mp B.disjoint hs h
    rw [glue_first B τ x h1, neckWeight, extend_zero_apply (neck_openEmbedding B τ).injective,
      firstBranch_apply B τ x h1, diskCut_of_mem hs, diskCut_of_not_mem h2,
      eta_swap_eq_one_of_quarter τ (B.exterior_norm_first x hs)]
    ring
  by_cases h2 : x ∈ (secondBranch B τ).source
  · have hs := (secondBranch_source B τ x h2).1
    have h1' : (x : X) ∉ B.first.source := fun h => Set.disjoint_left.mp B.disjoint h hs
    have hq := B.exterior_norm_second x hs
    have hne : B.second x ≠ 0 := norm_pos_iff.mp (by linarith)
    rw [glue_second B τ x h2, neckWeight, extend_zero_apply (neck_openEmbedding B τ).injective,
      secondBranch_apply B τ x h2, diskCut_of_mem hs, diskCut_of_not_mem h1']
    have hsw : τ.value / (τ.value / B.second x) = B.second x := by
      field_simp [τ.nonzero]
    rw [hsw]
    have : eta (τ.value / B.second x) = 1 := eta_swap_eq_one_of_quarter τ hq
    rw [this]
    ring
  · have hn : exteriorInclusion B τ x ∉ range (neckInclusion B τ) := by
      rintro ⟨z, hz⟩
      have := ((OpenGluing.left_eq_right (overlap B τ) x z).mp hz.symm).1
      rw [overlap_source] at this
      rcases this with h | h
      · exact h1 h
      · exact h2 h
    rw [neckWeight, extend_zero_of_not_mem _ hn]
    rw [diskCut_eq_zero_of_norm (e := B.first) (fun hs => by
        by_contra hlt
        exact h1 (firstBranch_mem_source B τ x hs (not_le.mp hlt))),
      diskCut_eq_zero_of_norm (e := B.second) (fun hs => by
        by_contra hlt
        exact h2 (secondBranch_mem_source B τ x hs (not_le.mp hlt)))]
    ring

theorem neckWeight_middle (z : τ.neck)
    (hp : neckInclusion B τ z ∉ range (exteriorInclusion B τ)) :
    neckWeight B τ (neckInclusion B τ z) = 1 := by
  rw [neckWeight, extend_zero_apply (neck_openEmbedding B τ).injective]
  have hz1 : ‖(z : ℂ)‖ < 1 := z.2.2
  have hzpos : 0 < ‖(z : ℂ)‖ := norm_pos_iff.mpr (neck_ne_zero τ z)
  have hA : ‖(z : ℂ)‖ ≤ 1 / 4 := by
    by_contra h
    have ht : (z : ℂ) ∈ B.first.target :=
      B.first_disk (by simpa [Metric.mem_closedBall, dist_zero_right] using hz1.le)
    have hsrc := B.first.map_target ht
    have hext : B.first.symm (z : ℂ) ∈ B.exterior :=
      B.first_outer_mem_exterior hsrc (by rw [B.first.right_inv ht]; exact not_le.mp h)
    obtain ⟨hb, heq⟩ := (first_graph B τ ⟨_, hext⟩ z).mpr rfl
    exact hp ⟨_, (glue_first B τ _ hb).trans (by rw [heq])⟩
  have hB : ‖τ.value / (z : ℂ)‖ ≤ 1 / 4 := by
    by_contra h
    have hw1 := inverse_coordinate_lt_one τ z
    have ht : τ.value / (z : ℂ) ∈ B.second.target :=
      B.second_disk (by simpa [Metric.mem_closedBall, dist_zero_right] using hw1.le)
    have hsrc := B.second.map_target ht
    have hext : B.second.symm (τ.value / (z : ℂ)) ∈ B.exterior := by
      rintro (hd | hd)
      · exact Set.disjoint_left.mp B.disjoint (deletedDisk_subset_source B.first B.first_disk hd)
          hsrc
      · obtain ⟨w, hw, hweq⟩ := hd
        have hwn : ‖w‖ ≤ (1 / 4 : ℝ) := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
        have hwt := quarter_disk_subset B.second_disk hw
        have := congrArg B.second hweq
        rw [B.second.right_inv hwt, B.second.right_inv ht] at this
        rw [this] at hwn
        exact h hwn
    obtain ⟨hb, heq⟩ := (second_graph B τ ⟨_, hext⟩ z).mpr rfl
    exact hp ⟨_, (glue_second B τ _ hb).trans (by rw [heq])⟩
  rw [eta_eq_one (by linarith), eta_eq_one (by linarith)]
  ring

/-- The fibre family: `(1 − η₁ − η₂) ρₖ` on the exterior charts, `η(z)η(τ/z)` on the neck. -/
def fibreFamily : ChartWeightFamily (plumbingLineAtlas B τ S hcharts hfirst hsecond A) where
  K := P.frames ⊕ Unit
  chart := Sum.elim (fun k => Sum.inl k.val) (fun _ => Sum.inr ())
  weight := Sum.elim (extWeight B τ S hcharts A P) (fun _ => neckWeight B τ)
  continuous := by
    rintro (k | _)
    · exact extWeight_continuous B τ S hcharts A P k
    · exact neckWeight_continuous B τ
  sum_one p := by
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique,
      Finset.sum_singleton]
    by_cases hp : p ∈ range (exteriorInclusion B τ)
    · obtain ⟨x, rfl⟩ := hp
      simp only [extWeight_exterior, neckWeight_exterior]
      rw [← Finset.mul_sum, P.sum_one]
      unfold bump
      ring
    · obtain ⟨z, rfl⟩ := (fiber_cover B τ p).resolve_left (fun ⟨x, hx⟩ => hp ⟨x, hx⟩)
      simp only [extWeight_of_not_mem B τ S hcharts A P _ hp, Finset.sum_const_zero,
        neckWeight_middle B τ z hp, zero_add]
  support := by
    rintro (k | _)
    · change tsupport (extWeight B τ S hcharts A P k) ⊆
        metricExteriorInclusion B τ '' ((S.chart k.val).subtypeRestr
          B.metricExterior_nonempty).source
      refine ((extWeight_hasCompactSupport B S hcharts A P k).tsupport_extend_zero_subset
        (metricExterior_openEmbedding B τ).continuous).trans (image_mono ?_)
      rw [OpenPartialHomeomorph.subtypeRestr_source]
      exact (tsupport_comp_val_subset (fun x => bump B x * P.weight k x)).trans
        (preimage_mono (tsupport_mul_subset_right.trans (P.support k)))
    · change tsupport (neckWeight B τ) ⊆
        neckInclusion B τ '' (τ.neck.openPartialHomeomorphSubtypeCoe τ.neck_nonempty).source
      refine ((neckWeight_hasCompactSupport τ).tsupport_extend_zero_subset
        (neck_openEmbedding B τ).continuous).trans (image_mono ?_)
      rw [TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_source]
      exact subset_univ _

/-! #### The two families read in their charts -/

theorem fibre_chartWeight_inl (k : P.frames) (z : ℂ) :
    (fibreFamily B τ S hcharts hfirst hsecond A P).chartWeight (Sum.inl k) z =
      (baseFamily B S hcharts A P e₁ e₂ he₁ he₂).chartWeight (Sum.inl k) z := by
  let c := (S.chart k.val).subtypeRestr B.metricExterior_nonempty
  by_cases hz : z ∈ c.target
  · have hz' : z ∈ (S.chart k.val).target := (S.chart k.val).subtypeRestr_target_subset B.metricExterior_nonempty hz
    rw [ChartWeightFamily.chartWeight_apply (fibreFamily B τ S hcharts hfirst hsecond A P) (k := Sum.inl k) (by exact hz),
      ChartWeightFamily.chartWeight_apply (baseFamily B S hcharts A P e₁ e₂ he₁ he₂) (k := Sum.inl k) (by exact hz')]
    change extWeight B τ S hcharts A P k (metricExteriorInclusion B τ (c.symm z)) =
      bump B ((S.chart k.val).symm z) * P.weight k ((S.chart k.val).symm z)
    rw [extWeight, extend_zero_apply (metricExterior_openEmbedding B τ).injective]
    have h := (S.chart k.val).subtypeRestr_symm_apply B.metricExterior_nonempty hz
    simp only [Function.comp_apply] at h
    rw [h]
  · rw [ChartWeightFamily.chartWeight_of_not_mem (fibreFamily B τ S hcharts hfirst hsecond A P) (k := Sum.inl k) (by exact hz)]
    by_cases hz2 : z ∈ (S.chart k.val).target
    · rw [ChartWeightFamily.chartWeight_apply (baseFamily B S hcharts A P e₁ e₂ he₁ he₂) (k := Sum.inl k) (by exact hz2)]
      change 0 = bump B ((S.chart k.val).symm z) * P.weight k ((S.chart k.val).symm z)
      have hnot : (S.chart k.val).symm z ∉ B.metricExterior := by
        intro hm
        apply hz
        have := (S.chart k.val).map_subtype_source B.metricExterior_nonempty
          (x := ⟨(S.chart k.val).symm z, hm⟩) ((S.chart k.val).map_target hz2)
        simpa [(S.chart k.val).right_inv hz2] using this
      rw [bump_eq_zero_of_not_metricExterior B hnot, zero_mul]
    · rw [ChartWeightFamily.chartWeight_of_not_mem (baseFamily B S hcharts A P e₁ e₂ he₁ he₂) (k := Sum.inl k) (by exact hz2)]

theorem fibre_chartWeight_inr (z : ℂ) :
    (fibreFamily B τ S hcharts hfirst hsecond A P).chartWeight (Sum.inr ()) z =
      Set.indicator (τ.neck : Set ℂ) (fun w => eta w * eta (τ.value / w)) z := by
  let c := τ.neck.openPartialHomeomorphSubtypeCoe τ.neck_nonempty
  by_cases hz : z ∈ (τ.neck : Set ℂ)
  · have hz' : z ∈ c.target := by
      rw [TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target]; exact hz
    rw [ChartWeightFamily.chartWeight_apply (fibreFamily B τ S hcharts hfirst hsecond A P) (k := Sum.inr ()) (by exact hz'),
      Set.indicator_of_mem hz]
    change neckWeight B τ (neckInclusion B τ (c.symm z)) = _
    rw [neckWeight, extend_zero_apply (neck_openEmbedding B τ).injective]
    have h : ((c.symm z : τ.neck) : ℂ) = z := c.right_inv hz'
    simp only [h]
  · have hz' : z ∉ c.target := by
      rw [TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target]; exact hz
    rw [ChartWeightFamily.chartWeight_of_not_mem (fibreFamily B τ S hcharts hfirst hsecond A P) (k := Sum.inr ()) (by exact hz'),
      Set.indicator_of_notMem hz]

theorem eta_eq_zero_of_not_mem_target {e : OpenPartialHomeomorph X ℂ}
    (he : Metric.closedBall (0 : ℂ) 1 ⊆ e.target) {z : ℂ} (hz : z ∉ e.target) : eta z = 0 := by
  apply eta_eq_zero
  by_contra h
  exact hz (he (by simp only [Metric.mem_closedBall, dist_zero_right]; linarith))

theorem base_chartWeight_first (z : ℂ) :
    (baseFamily B S hcharts A P e₁ e₂ he₁ he₂).chartWeight (Sum.inr false) z = eta z := by
  by_cases hz : z ∈ (S.chart e₁).target
  · rw [ChartWeightFamily.chartWeight_apply (baseFamily B S hcharts A P e₁ e₂ he₁ he₂) (k := Sum.inr false) (by exact hz)]
    change diskCut B.first ((S.chart e₁).symm z) = eta z
    rw [he₁] at hz ⊢
    exact diskCut_symm hz
  · rw [ChartWeightFamily.chartWeight_of_not_mem (baseFamily B S hcharts A P e₁ e₂ he₁ he₂) (k := Sum.inr false) (by exact hz)]
    rw [he₁] at hz
    exact (eta_eq_zero_of_not_mem_target B.first_disk hz).symm

theorem base_chartWeight_second (z : ℂ) :
    (baseFamily B S hcharts A P e₁ e₂ he₁ he₂).chartWeight (Sum.inr true) z = eta z := by
  by_cases hz : z ∈ (S.chart e₂).target
  · rw [ChartWeightFamily.chartWeight_apply (baseFamily B S hcharts A P e₁ e₂ he₁ he₂) (k := Sum.inr true) (by exact hz)]
    change diskCut B.second ((S.chart e₂).symm z) = eta z
    rw [he₂] at hz ⊢
    exact diskCut_symm hz
  · rw [ChartWeightFamily.chartWeight_of_not_mem (baseFamily B S hcharts A P e₁ e₂ he₁ he₂) (k := Sum.inr true) (by exact hz)]
    rw [he₂] at hz
    exact (eta_eq_zero_of_not_mem_target B.second_disk hz).symm

theorem fibreFamily_integral (D : (plumbingLineAtlas B τ S hcharts hfirst hsecond A).ι → ℂ → ℝ) :
    (fibreFamily B τ S hcharts hfirst hsecond A P).familyIntegral D =
      (∑ k : P.frames, ∫ z, (fibreFamily B τ S hcharts hfirst hsecond A P).chartWeight (Sum.inl k) z * D (Sum.inl k.val) z) +
        ∫ z, (fibreFamily B τ S hcharts hfirst hsecond A P).chartWeight (Sum.inr ()) z * D (Sum.inr ()) z := by
  unfold ChartWeightFamily.familyIntegral
  exact (Fintype.sum_sum_type _).trans (by simp; rfl)

theorem baseFamily_integral (D : (CitedInputs.baseLineAtlas S hcharts A).ι → ℂ → ℝ) :
    (baseFamily B S hcharts A P e₁ e₂ he₁ he₂).familyIntegral D =
      (∑ k : P.frames, ∫ z, (baseFamily B S hcharts A P e₁ e₂ he₁ he₂).chartWeight (Sum.inl k) z * D k.val z) +
        ((∫ z, (baseFamily B S hcharts A P e₁ e₂ he₁ he₂).chartWeight (Sum.inr true) z * D e₂ z) +
          ∫ z, (baseFamily B S hcharts A P e₁ e₂ he₁ he₂).chartWeight (Sum.inr false) z * D e₁ z) := by
  unfold ChartWeightFamily.familyIntegral
  exact (Fintype.sum_sum_type _).trans (by rw [Fintype.sum_bool]; rfl)

end Families

/-! ### The locality theorem -/

/-- The neck curvature term `∫_neck η(z)η(τ/z) Δ log N_τ(a₁, a₂)`. -/
def neckCurvatureTerm (τ : Parameter) (a₁ a₂ : ℂ → ℝ) : ℝ :=
  ∫ z, Set.indicator (τ.neck : Set ℂ) (fun w => eta w * eta (τ.value / w)) z *
    chartHeatMetricJetLaplacian (fun w => Real.log (neckDensity τ a₁ a₂ w)) z

/-- The disk curvature term `∫ η Δ log a`. -/
def diskCurvatureTerm (a : ℂ → ℝ) : ℝ :=
  ∫ z, eta z * chartHeatMetricJetLaplacian (fun w => Real.log (a w)) z

section Locality

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  (B : BaseCharts X) (τ : Parameter) (S : ArithCoh.Jorgenson.Surface.FiniteHolAtlas X)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
  (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))
  (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)

include e₁ e₂ he₁ he₂ in
/-- **Locality of the area-log heat coefficient under plumbing.** -/
theorem plumbing_areaLog_locality :
    (complexFibrePartitionHeatAreaLogIntegral (plumbingLineAtlas B τ S hcharts hfirst hsecond A)
        (plumbingPartition B τ S hcharts hfirst hsecond A)
        (plumbingArea B τ S hcharts hfirst hsecond A)).re =
      (complexFibrePartitionHeatAreaLogIntegral (CitedInputs.baseLineAtlas S hcharts A)
          (CitedInputs.basePartition S hcharts A) (CitedInputs.baseArea S hcharts A)).re +
        neckCurvatureTerm τ (A.weight ⟨B.first, hfirst⟩) (A.weight ⟨B.second, hsecond⟩) -
        diskCurvatureTerm (A.weight ⟨B.first, hfirst⟩) -
        diskCurvatureTerm (A.weight ⟨B.second, hsecond⟩) := by
  set P := CitedInputs.basePartition S hcharts A
  rw [areaLog_re_eq_familyIntegral _ _ _ (fibreFamily B τ S hcharts hfirst hsecond A P),
    areaLog_re_eq_familyIntegral _ _ _ (baseFamily B S hcharts A P e₁ e₂ he₁ he₂),
    fibreFamily_integral, baseFamily_integral]
  have hinl : ∀ k : P.frames,
      (∫ z, (fibreFamily B τ S hcharts hfirst hsecond A P).chartWeight (Sum.inl k) z *
        areaLogDensity _ (plumbingArea B τ S hcharts hfirst hsecond A) (Sum.inl k.val) z) =
      ∫ z, (baseFamily B S hcharts A P e₁ e₂ he₁ he₂).chartWeight (Sum.inl k) z *
        areaLogDensity _ (CitedInputs.baseArea S hcharts A) k.val z := by
    intro k
    congr 1
    funext z
    rw [fibre_chartWeight_inl B τ S hcharts hfirst hsecond A P e₁ e₂ he₁ he₂]
    rfl
  simp only [hinl]
  have hneck : (∫ z, (fibreFamily B τ S hcharts hfirst hsecond A P).chartWeight (Sum.inr ()) z *
        areaLogDensity _ (plumbingArea B τ S hcharts hfirst hsecond A) (Sum.inr ()) z) =
      neckCurvatureTerm τ (A.weight ⟨B.first, hfirst⟩) (A.weight ⟨B.second, hsecond⟩) := by
    unfold neckCurvatureTerm
    congr 1
    funext z
    rw [fibre_chartWeight_inr B τ S hcharts hfirst hsecond A P]
    rfl
  have hw₁ : A.weight ⟨S.chart e₁, hcharts e₁⟩ = A.weight ⟨B.first, hfirst⟩ := by
    congr 1; exact Subtype.ext he₁
  have hw₂ : A.weight ⟨S.chart e₂, hcharts e₂⟩ = A.weight ⟨B.second, hsecond⟩ := by
    congr 1; exact Subtype.ext he₂
  have hd₁ : (∫ z, (baseFamily B S hcharts A P e₁ e₂ he₁ he₂).chartWeight (Sum.inr false) z *
        areaLogDensity _ (CitedInputs.baseArea S hcharts A) e₁ z) =
      diskCurvatureTerm (A.weight ⟨B.first, hfirst⟩) := by
    unfold diskCurvatureTerm
    congr 1
    funext z
    rw [base_chartWeight_first B S hcharts A P e₁ e₂ he₁ he₂]
    change eta z * chartHeatMetricJetLaplacian
      (fun w => Real.log (A.weight ⟨S.chart e₁, hcharts e₁⟩ w)) z = _
    rw [hw₁]
  have hd₂ : (∫ z, (baseFamily B S hcharts A P e₁ e₂ he₁ he₂).chartWeight (Sum.inr true) z *
        areaLogDensity _ (CitedInputs.baseArea S hcharts A) e₂ z) =
      diskCurvatureTerm (A.weight ⟨B.second, hsecond⟩) := by
    unfold diskCurvatureTerm
    congr 1
    funext z
    rw [base_chartWeight_second B S hcharts A P e₁ e₂ he₁ he₂]
    change eta z * chartHeatMetricJetLaplacian
      (fun w => Real.log (A.weight ⟨S.chart e₂, hcharts e₂⟩ w)) z = _
    rw [hw₂]
  rw [hneck, hd₁, hd₂]
  ring

end Locality

end ArithCoh.Archimedean.AtlasPort.ZetaZeroGenus
