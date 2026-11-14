module

public import RequestProject.Jorgenson.Gluing.ExteriorTransferDensity
public import RequestProject.Jorgenson.Surface.AtlasIndependencePartition

/-!
# The exterior transfer, part 10: matched weight families on base and fibre (T5/T6)

Two `ChartWeightFamily`s that read the same exterior weights on both surfaces:

* `capBump`: `= 1` on `|u| ≤ ⅝`, `= 0` on `|u| ≥ ⅞`; `χ = χ₁ + χ₂` its readings in the two
  marked charts of the base;
* `baseFam Pc`: the weights `(1 − χ) ψₖ` (`ψ = Pc`) in the charts of `Pc`, and `χ₁`, `χ₂` in the
  marked charts;
* `fibFam Pc`: the same weights `(1 − χ) ψₖ`, transported to the fibre through
  `exteriorInclusion` (`extZ`, extension by zero) in the exterior charts `inl`, and the
  complement `χ_N = 1 − Σ` in the neck chart.

`(1 − χ) ψₖ` lives on the metric exterior (`tsupport_wk_metricExterior`); `χ_N` reads `b(z)` on
the first end, `b(τ/z)` on the second end and `1` in the middle (`chiN_neck`).
-/

@[expose] public noncomputable section

open scoped ContDiff Topology Manifold Real
open Set Filter
open ArithCoh.Archimedean.AtlasPort ArithCoh.Archimedean.AtlasPort.ZetaZeroGenus
open ArithCoh.Archimedean.AtlasPort.AtlasIndependence
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.Conformal ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration.SpinGeometry

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.ExteriorTransfer

/-! ### Generic -/

theorem frameSmooth_continuous {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐]
    (𝔛 : LineAtlas 𝔐) {ρ : 𝔐 → ℝ} (h : ComplexFibreFrameSmoothWeight 𝔛 ρ) : Continuous ρ := by
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨i, hi⟩ := complexFibreLineFrameChart_exists_at 𝔛 p
  let φ := complexFibreLineFrameChart 𝔛 i
  have hs : ContinuousAt (fun z => ρ (φ.symm z)) (φ p) :=
    (h i).continuousOn.continuousAt (φ.open_target.mem_nhds (φ.map_source hi))
  have hc := hs.comp (φ.continuousAt hi)
  apply hc.congr_of_eventuallyEq
  filter_upwards [φ.open_source.mem_nhds hi] with q hq
  change ρ q = ρ (φ.symm (φ q))
  rw [φ.left_inv hq]

/-- The bump `1 − radialCut ⅝ ⅞`. -/
def capBump (u : ℂ) : ℝ := 1 - radialCut (5 / 8) (7 / 8) u

theorem capBump_contDiff : ContDiff ℝ ∞ capBump := contDiff_const.sub (radialCut_contDiff _ _)

theorem capBump_one {u : ℂ} (hu : ‖u‖ ≤ 5 / 8) : capBump u = 1 := by
  rw [capBump, radialCut_zero (by norm_num) (by norm_num) hu, sub_zero]

theorem capBump_zero {u : ℂ} (hu : 7 / 8 ≤ ‖u‖) : capBump u = 0 := by
  rw [capBump, radialCut_one (by norm_num) (by norm_num) hu, sub_self]

theorem capBump_tsupport : tsupport capBump ⊆ Metric.closedBall 0 (7 / 8) := by
  refine closure_minimal (fun u hu => ?_) Metric.isClosed_closedBall
  by_contra h
  simp only [Metric.mem_closedBall, dist_zero_right, not_le] at h
  exact hu (capBump_zero h.le)

theorem capBump_hasCompactSupport : HasCompactSupport capBump :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) capBump_tsupport

section Family

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X) (P : SpinAtlas S)
  (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)

include he₁ in
theorem capBump_sub_first : tsupport capBump ⊆ (complexFibreLineFrameChart (spinLineAtlas P) e₁).target :=
  capBump_tsupport.trans ((Metric.closedBall_subset_closedBall (show (7/8 : ℝ) ≤ 1 by norm_num)).trans
    (by change _ ⊆ (S.chart e₁).target; rw [he₁]; exact B.first_disk))

include he₂ in
theorem capBump_sub_second :
    tsupport capBump ⊆ (complexFibreLineFrameChart (spinLineAtlas P) e₂).target :=
  capBump_tsupport.trans ((Metric.closedBall_subset_closedBall (show (7/8 : ℝ) ≤ 1 by norm_num)).trans
    (by change _ ⊆ (S.chart e₂).target; rw [he₂]; exact B.second_disk))

/-- The bump read in the first marked chart. -/
def chi₁ : X → ℝ := chartExtend (spinLineAtlas P) e₁ capBump

/-- The bump read in the second marked chart. -/
def chi₂ : X → ℝ := chartExtend (spinLineAtlas P) e₂ capBump

include he₁ in
theorem chi₁_continuous : Continuous (chi₁ S P e₁) :=
  frameSmooth_continuous _ (chartExtend_frameSmooth _ _ capBump_contDiff capBump_hasCompactSupport
    (capBump_sub_first B S P e₁ he₁))

include he₂ in
theorem chi₂_continuous : Continuous (chi₂ S P e₂) :=
  frameSmooth_continuous _ (chartExtend_frameSmooth _ _ capBump_contDiff capBump_hasCompactSupport
    (capBump_sub_second B S P e₂ he₂))

include he₁ in
theorem chi₁_tsupport : tsupport (chi₁ S P e₁) ⊆ (S.chart e₁).source :=
  (chartExtend_tsupport_subset _ _ capBump_hasCompactSupport (capBump_sub_first B S P e₁ he₁)).trans
    (chartExtend_image_subset_source _ _ (capBump_sub_first B S P e₁ he₁))

include he₂ in
theorem chi₂_tsupport : tsupport (chi₂ S P e₂) ⊆ (S.chart e₂).source :=
  (chartExtend_tsupport_subset _ _ capBump_hasCompactSupport (capBump_sub_second B S P e₂ he₂)).trans
    (chartExtend_image_subset_source _ _ (capBump_sub_second B S P e₂ he₂))

include he₁ in
theorem chi₁_apply_first {x : X} (hx : x ∈ B.first.source) : chi₁ S P e₁ x = capBump (B.first x) := by
  rw [chi₁, chartExtend_of_mem _ _ (show x ∈ (S.chart e₁).source by rw [he₁]; exact hx)]
  change capBump (S.chart e₁ x) = _
  rw [he₁]

include he₁ in
theorem chi₁_apply_not {x : X} (hx : x ∉ B.first.source) : chi₁ S P e₁ x = 0 :=
  chartExtend_of_not_mem _ _ (show x ∉ (S.chart e₁).source by rw [he₁]; exact hx)

include he₂ in
theorem chi₂_apply_second {x : X} (hx : x ∈ B.second.source) :
    chi₂ S P e₂ x = capBump (B.second x) := by
  rw [chi₂, chartExtend_of_mem _ _ (show x ∈ (S.chart e₂).source by rw [he₂]; exact hx)]
  change capBump (S.chart e₂ x) = _
  rw [he₂]

include he₂ in
theorem chi₂_apply_not {x : X} (hx : x ∉ B.second.source) : chi₂ S P e₂ x = 0 :=
  chartExtend_of_not_mem _ _ (show x ∉ (S.chart e₂).source by rw [he₂]; exact hx)

/-- `χ = χ₁ + χ₂`. -/
def chi (x : X) : ℝ := chi₁ S P e₁ x + chi₂ S P e₂ x

include he₁ he₂ in
theorem chi_continuous : Continuous (chi S P e₁ e₂) :=
  (chi₁_continuous B S P e₁ he₁).add (chi₂_continuous B S P e₂ he₂)

/-- The open set where `χ = 1`: the `⅝` disks of both marked charts. -/
def innerSet : Set X :=
  {x | x ∈ B.first.source ∧ ‖B.first x‖ < 5 / 8} ∪ {x | x ∈ B.second.source ∧ ‖B.second x‖ < 5 / 8}

theorem innerSet_isOpen : IsOpen (innerSet B) := by
  apply IsOpen.union
  · exact B.first.continuousOn.isOpen_inter_preimage B.first.open_source
      (isOpen_lt continuous_norm continuous_const)
  · exact B.second.continuousOn.isOpen_inter_preimage B.second.open_source
      (isOpen_lt continuous_norm continuous_const)

include he₁ he₂ in
theorem chi_eq_one_of_inner {x : X} (hx : x ∈ innerSet B) : chi S P e₁ e₂ x = 1 := by
  rcases hx with ⟨hs, hn⟩ | ⟨hs, hn⟩
  · have hn2 : x ∉ B.second.source := fun h => Set.disjoint_left.mp B.disjoint hs h
    rw [chi, chi₁_apply_first B S P e₁ he₁ hs, chi₂_apply_not B S P e₂ he₂ hn2,
      capBump_one hn.le, add_zero]
  · have hn1 : x ∉ B.first.source := fun h => Set.disjoint_left.mp B.disjoint h hs
    rw [chi, chi₁_apply_not B S P e₁ he₁ hn1, chi₂_apply_second B S P e₂ he₂ hs,
      capBump_one hn.le, zero_add]

include he₁ he₂ in
theorem tsupport_one_sub_chi : tsupport (fun x => 1 - chi S P e₁ e₂ x) ⊆ (innerSet B)ᶜ := by
  refine closure_minimal (fun x hx => ?_) (innerSet_isOpen B).isClosed_compl
  intro hin
  exact hx (by simp only; rw [chi_eq_one_of_inner B S P e₁ e₂ he₁ he₂ hin, sub_self])

theorem innerSet_compl_metricExterior : (innerSet B)ᶜ ⊆ (B.metricExterior : Set X) := by
  intro x hx hdel
  apply hx
  rcases hdel with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
  · have hut : u ∈ B.first.target :=
      B.first_disk ((Metric.closedBall_subset_closedBall (by norm_num)) hu)
    left
    refine ⟨B.first.map_target hut, ?_⟩
    rw [B.first.right_inv hut]
    have : ‖u‖ ≤ 1 / 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
    linarith
  · have hut : u ∈ B.second.target :=
      B.second_disk ((Metric.closedBall_subset_closedBall (by norm_num)) hu)
    right
    refine ⟨B.second.map_target hut, ?_⟩
    rw [B.second.right_inv hut]
    have : ‖u‖ ≤ 1 / 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
    linarith

variable (Pc : ComplexFibreFiniteFramePartition (spinLineAtlas P))

/-- The exterior weights `(1 − χ) ψₖ`. -/
def wk (k : Pc.frames) (x : X) : ℝ := (1 - chi S P e₁ e₂ x) * Pc.weight k x

include he₁ he₂ in
theorem wk_continuous (k : Pc.frames) : Continuous (wk S P e₁ e₂ Pc k) :=
  (continuous_const.sub (chi_continuous B S P e₁ e₂ he₁ he₂)).mul
    (partitionWeight_continuous _ Pc k)

include he₁ he₂ in
theorem tsupport_wk_inner (k : Pc.frames) : tsupport (wk S P e₁ e₂ Pc k) ⊆ (innerSet B)ᶜ :=
  (tsupport_mul_subset_left (f := fun x => 1 - chi S P e₁ e₂ x)).trans
    (tsupport_one_sub_chi B S P e₁ e₂ he₁ he₂)

include he₁ he₂ in
theorem tsupport_wk_metricExterior (k : Pc.frames) :
    tsupport (wk S P e₁ e₂ Pc k) ⊆ (B.metricExterior : Set X) :=
  (tsupport_wk_inner B S P e₁ e₂ he₁ he₂ Pc k).trans (innerSet_compl_metricExterior B)

include he₁ he₂ in
theorem tsupport_wk_exterior (k : Pc.frames) :
    tsupport (wk S P e₁ e₂ Pc k) ⊆ (B.exterior : Set X) :=
  (tsupport_wk_metricExterior B S P e₁ e₂ he₁ he₂ Pc k).trans (metricExterior_subset B)

include he₁ he₂ in
theorem tsupport_wk_source (k : Pc.frames) :
    tsupport (wk S P e₁ e₂ Pc k) ⊆ (S.chart k.val).source :=
  (tsupport_mul_subset_right (g := Pc.weight k)).trans (Pc.support k)

theorem sum_wk (x : X) : ∑ k, wk S P e₁ e₂ Pc k x = 1 - chi S P e₁ e₂ x := by
  simp only [wk, ← Finset.mul_sum, Pc.sum_one, mul_one]

/-- **The base weight family.** -/
def baseFam : ChartWeightFamily (spinLineAtlas P) where
  K := Pc.frames ⊕ Bool
  chart := Sum.elim Subtype.val (fun b => cond b e₂ e₁)
  weight := Sum.elim (wk S P e₁ e₂ Pc) (fun b => cond b (chi₂ S P e₂) (chi₁ S P e₁))
  continuous := by
    rintro (k | (_ | _))
    · exact wk_continuous B S P e₁ e₂ he₁ he₂ Pc k
    · exact chi₁_continuous B S P e₁ he₁
    · exact chi₂_continuous B S P e₂ he₂
  sum_one p := by
    rw [Fintype.sum_sum_type, Fintype.sum_bool]
    simp only [Sum.elim_inl, Sum.elim_inr, cond_true, cond_false]
    rw [sum_wk S P e₁ e₂ Pc p, chi]
    ring
  support := by
    rintro (k | (_ | _))
    · exact tsupport_wk_source B S P e₁ e₂ he₁ he₂ Pc k
    · exact chi₁_tsupport B S P e₁ he₁
    · exact chi₂_tsupport B S P e₂ he₂

/-! ### Extension by zero along the exterior inclusion -/

/-- Extension by zero of a function on `X` along `exteriorInclusion`. -/
def extZ (h : X → ℝ) (p : Fiber B τ) : ℝ := by
  classical
  exact if hp : ∃ x : B.exterior, exteriorInclusion B τ x = p then h ((Classical.choose hp : B.exterior) : X) else 0

theorem extZ_apply (h : X → ℝ) (x : B.exterior) : extZ B τ h (exteriorInclusion B τ x) = h x := by
  classical
  have hp : ∃ y : B.exterior, exteriorInclusion B τ y = exteriorInclusion B τ x := ⟨x, rfl⟩
  rw [extZ, dif_pos hp,
    show Classical.choose hp = x from (exterior_openEmbedding B τ).injective (Classical.choose_spec hp)]

theorem extZ_off (h : X → ℝ) {p : Fiber B τ} (hp : ¬ ∃ x : B.exterior, exteriorInclusion B τ x = p) :
    extZ B τ h p = 0 := by
  classical
  rw [extZ, dif_neg hp]

/-- The image in the fibre of a closed subset of `X` inside the exterior. -/
def extImage (K : Set X) : Set (Fiber B τ) := exteriorInclusion B τ '' (Subtype.val ⁻¹' K)

theorem extImage_isClosed {K : Set X} (hK : IsClosed K) (hKe : K ⊆ (B.exterior : Set X)) :
    IsClosed (extImage B τ K) := by
  have hc : IsCompact (Subtype.val ⁻¹' K : Set B.exterior) := by
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
    have he : (Subtype.val '' (Subtype.val ⁻¹' K : Set B.exterior)) = K := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩; exact hx
      · intro hy; exact ⟨⟨y, hKe hy⟩, hy, rfl⟩
    rw [he]
    exact hK.isCompact
  exact (hc.image (exterior_openEmbedding B τ).continuous).isClosed

theorem extZ_zero_off_image {h : X → ℝ} {p : Fiber B τ} (hp : p ∉ extImage B τ (tsupport h)) :
    extZ B τ h p = 0 := by
  by_cases hx : ∃ x : B.exterior, exteriorInclusion B τ x = p
  · obtain ⟨x, rfl⟩ := hx
    rw [extZ_apply]
    exact image_eq_zero_of_notMem_tsupport fun h' => hp ⟨x, h', rfl⟩
  · exact extZ_off B τ h hx

theorem extZ_continuous {h : X → ℝ} (hc : Continuous h) (hK : tsupport h ⊆ (B.exterior : Set X)) :
    Continuous (extZ B τ h) := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : p ∈ Set.range (exteriorInclusion B τ)
  · obtain ⟨x, rfl⟩ := hp
    rw [← (exterior_openEmbedding B τ).continuousAt_iff]
    have : (extZ B τ h ∘ exteriorInclusion B τ) = fun y : B.exterior => h (y : X) := by
      funext y; exact extZ_apply B τ h y
    rw [this]
    exact (hc.comp continuous_subtype_val).continuousAt
  · have hni : p ∉ extImage B τ (tsupport h) := fun ⟨x, _, hx⟩ => hp ⟨x, hx⟩
    apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [(extImage_isClosed B τ (isClosed_tsupport h) hK).isOpen_compl.mem_nhds hni]
      with q hq
    exact extZ_zero_off_image B τ hq

theorem extZ_tsupport {h : X → ℝ} (hK : tsupport h ⊆ (B.exterior : Set X)) :
    tsupport (extZ B τ h) ⊆ extImage B τ (tsupport h) :=
  closure_minimal (fun p hp => by
    by_contra h'
    exact hp (extZ_zero_off_image B τ h')) (extImage_isClosed B τ (isClosed_tsupport h) hK)

/-! ### The fibre family -/

/-- The neck weight `χ_N = 1 − Σₖ extZ ((1 − χ) ψₖ)`. -/
def chiN (p : Fiber B τ) : ℝ := 1 - ∑ k, extZ B τ (wk S P e₁ e₂ Pc k) p

theorem chiN_ext (x : B.exterior) : chiN B τ S P e₁ e₂ Pc (exteriorInclusion B τ x) =
    chi S P e₁ e₂ x := by
  rw [chiN]
  simp only [extZ_apply]
  rw [sum_wk]; ring

theorem chiN_off {p : Fiber B τ} (hp : ¬ ∃ x : B.exterior, exteriorInclusion B τ x = p) :
    chiN B τ S P e₁ e₂ Pc p = 1 := by
  rw [chiN]
  simp only [extZ_off B τ _ hp, Finset.sum_const_zero, sub_zero]

/-- The open set where `χ = 0`: outside the closed `⅞` disks. -/
def outerSet : Set X :=
  (B.first.symm '' Metric.closedBall 0 (7 / 8) ∪ B.second.symm '' Metric.closedBall 0 (7 / 8))ᶜ

theorem outerSet_isOpen : IsOpen (outerSet B) := by
  refine (IsClosed.union ?_ ?_).isOpen_compl
  · exact ((isCompact_closedBall _ _).image_of_continuousOn (B.first.continuousOn_symm.mono
      ((Metric.closedBall_subset_closedBall (by norm_num)).trans B.first_disk))).isClosed
  · exact ((isCompact_closedBall _ _).image_of_continuousOn (B.second.continuousOn_symm.mono
      ((Metric.closedBall_subset_closedBall (by norm_num)).trans B.second_disk))).isClosed

include he₁ he₂ in
theorem chi_zero_of_outer {x : X} (hx : x ∈ outerSet B) : chi S P e₁ e₂ x = 0 := by
  have h1 : chi₁ S P e₁ x = 0 := by
    by_cases hs : x ∈ B.first.source
    · rw [chi₁_apply_first B S P e₁ he₁ hs]
      apply capBump_zero
      by_contra hlt
      apply hx
      left
      exact ⟨B.first x, by simpa [Metric.mem_closedBall, dist_zero_right] using (not_le.mp hlt).le,
        B.first.left_inv hs⟩
    · exact chi₁_apply_not B S P e₁ he₁ hs
  have h2 : chi₂ S P e₂ x = 0 := by
    by_cases hs : x ∈ B.second.source
    · rw [chi₂_apply_second B S P e₂ he₂ hs]
      apply capBump_zero
      by_contra hlt
      apply hx
      right
      exact ⟨B.second x, by simpa [Metric.mem_closedBall, dist_zero_right] using (not_le.mp hlt).le,
        B.second.left_inv hs⟩
    · exact chi₂_apply_not B S P e₂ he₂ hs
  rw [chi, h1, h2, add_zero]

include he₁ he₂ in
theorem chiN_tsupport :
    tsupport (chiN B τ S P e₁ e₂ Pc) ⊆ (differentialChart B τ S (Sum.inr ())).source := by
  set O : Set (Fiber B τ) := exteriorInclusion B τ '' (Subtype.val ⁻¹' outerSet B)
  have hO : IsOpen O := (exterior_openEmbedding B τ).isOpenMap _
    ((outerSet_isOpen B).preimage continuous_subtype_val)
  have h0 : tsupport (chiN B τ S P e₁ e₂ Pc) ⊆ Oᶜ := by
    refine closure_minimal (fun p hp hpO => ?_) hO.isClosed_compl
    obtain ⟨x, hx, rfl⟩ := hpO
    exact hp (by rw [chiN_ext, chi_zero_of_outer B S P e₁ e₂ he₁ he₂ hx])
  refine h0.trans fun p hp => ?_
  rcases fiber_cover B τ p with ⟨x, rfl⟩ | ⟨z, rfl⟩
  · have hx : (x : X) ∉ outerSet B := fun h => hp ⟨x, h, rfl⟩
    simp only [outerSet, mem_compl_iff, not_not] at hx
    rcases hx with ⟨u, hu, hxu⟩ | ⟨u, hu, hxu⟩
    · have hut : u ∈ B.first.target :=
        B.first_disk ((Metric.closedBall_subset_closedBall (by norm_num)) hu)
      have hs : (x : X) ∈ B.first.source := by rw [← hxu]; exact B.first.map_target hut
      have h1 : ‖B.first x‖ < 1 := by
        rw [← hxu, B.first.right_inv hut]
        have : ‖u‖ ≤ 7 / 8 := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
        linarith
      rw [ext_eq_neck_first B τ x hs h1]; exact inr_source B τ S _
    · have hut : u ∈ B.second.target :=
        B.second_disk ((Metric.closedBall_subset_closedBall (by norm_num)) hu)
      have hs : (x : X) ∈ B.second.source := by rw [← hxu]; exact B.second.map_target hut
      have h1 : ‖B.second x‖ < 1 := by
        rw [← hxu, B.second.right_inv hut]
        have : ‖u‖ ≤ 7 / 8 := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
        linarith
      rw [ext_eq_neck_second B τ x hs h1]; exact inr_source B τ S _
  · exact inr_source B τ S z

include he₁ he₂ in
theorem extZ_wk_tsupport (k : Pc.frames) :
    tsupport (extZ B τ (wk S P e₁ e₂ Pc k)) ⊆
      (differentialChart B τ S (Sum.inl k.val)).source := by
  refine (extZ_tsupport B τ (tsupport_wk_exterior B S P e₁ e₂ he₁ he₂ Pc k)).trans ?_
  rintro _ ⟨x, hx, rfl⟩
  exact (inl_source_iff B τ S k.val x).2 (tsupport_wk_source B S P e₁ e₂ he₁ he₂ Pc k hx)

/-- **The fibre weight family.** -/
def fibFam : ChartWeightFamily (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) where
  K := Pc.frames ⊕ Unit
  chart := Sum.elim (fun k => Sum.inl k.val) (fun _ => Sum.inr ())
  weight := Sum.elim (fun k => extZ B τ (wk S P e₁ e₂ Pc k)) (fun _ => chiN B τ S P e₁ e₂ Pc)
  continuous := by
    rintro (k | _)
    · exact extZ_continuous B τ (wk_continuous B S P e₁ e₂ he₁ he₂ Pc k)
        (tsupport_wk_exterior B S P e₁ e₂ he₁ he₂ Pc k)
    · exact continuous_const.sub (continuous_finset_sum _ fun k _ =>
        extZ_continuous B τ (wk_continuous B S P e₁ e₂ he₁ he₂ Pc k)
          (tsupport_wk_exterior B S P e₁ e₂ he₁ he₂ Pc k))
  sum_one p := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Finset.univ_unique, Finset.sum_singleton, chiN]
    ring
  support := by
    rintro (k | _)
    · exact extZ_wk_tsupport B τ S P e₁ e₂ he₁ he₂ Pc k
    · exact chiN_tsupport B τ S P e₁ e₂ he₁ he₂ Pc

/-! ### The neck weight on the neck -/

include he₁ he₂ in
theorem chiN_neck (z : τ.neck) :
    chiN B τ S P e₁ e₂ Pc (neckInclusion B τ z) =
      if 1 / 4 < ‖(z : ℂ)‖ then capBump z
      else if 1 / 4 < ‖τ.value / (z : ℂ)‖ then capBump (τ.value / z) else 1 := by
  have hzt : (z : ℂ) ∈ B.first.target :=
    B.first_disk (by simpa [Metric.mem_closedBall, dist_zero_right] using z.2.2.le)
  have hw1 := inverse_coordinate_lt_one τ z
  have hwt : τ.value / (z : ℂ) ∈ B.second.target :=
    B.second_disk (by simpa [Metric.mem_closedBall, dist_zero_right] using hw1.le)
  by_cases h1 : 1 / 4 < ‖(z : ℂ)‖
  · rw [if_pos h1]
    have hs := B.first.map_target hzt
    have hext : B.first.symm z ∈ (B.exterior : Set X) := B.first_outer_mem_exterior hs
      (by rw [B.first.right_inv hzt]; exact h1)
    have he : exteriorInclusion B τ ⟨_, hext⟩ = neckInclusion B τ z :=
      (neck_eq_ext_iff B τ z ⟨_, hext⟩).2 (Or.inl rfl)
    rw [← he, chiN_ext, chi, chi₁_apply_first B S P e₁ he₁ hs,
      chi₂_apply_not B S P e₂ he₂ (fun h => Set.disjoint_left.mp B.disjoint hs h),
      B.first.right_inv hzt, add_zero]
  · rw [if_neg h1]
    by_cases h2 : 1 / 4 < ‖τ.value / (z : ℂ)‖
    · rw [if_pos h2]
      have hs := B.second.map_target hwt
      have hext : B.second.symm (τ.value / z) ∈ (B.exterior : Set X) := by
        intro hdel
        rcases hdel with hd | hd
        · exact Set.disjoint_left.mp B.disjoint (deletedDisk_subset_source B.first B.first_disk hd) hs
        · obtain ⟨u, hu, hxu⟩ := hd
          have hut := quarter_disk_subset B.second_disk hu
          have : u = τ.value / z := by
            have := congrArg B.second hxu
            rwa [B.second.right_inv hut, B.second.right_inv hwt] at this
          subst this
          have : ‖τ.value / (z : ℂ)‖ ≤ 1 / 4 := by
            simpa [Metric.mem_closedBall, dist_zero_right] using hu
          linarith
      have he : exteriorInclusion B τ ⟨_, hext⟩ = neckInclusion B τ z :=
        (neck_eq_ext_iff B τ z ⟨_, hext⟩).2 (Or.inr rfl)
      rw [← he, chiN_ext, chi, chi₂_apply_second B S P e₂ he₂ hs,
        chi₁_apply_not B S P e₁ he₁ (fun h => Set.disjoint_left.mp B.disjoint h hs),
        B.second.right_inv hwt, zero_add]
    · rw [if_neg h2]
      apply chiN_off
      rintro ⟨x, hx⟩
      rcases (neck_eq_ext_iff B τ z x).1 hx with hb | hb
      · have hs : (x : X) ∈ B.first.source := by rw [hb]; exact B.first.map_target hzt
        have := B.exterior_norm_first x hs
        rw [hb, B.first.right_inv hzt] at this
        exact h1 this
      · have hs : (x : X) ∈ B.second.source := by rw [hb]; exact B.second.map_target hwt
        have := B.exterior_norm_second x hs
        rw [hb, B.second.right_inv hwt] at this
        exact h2 this

end Family

end ArithCoh.Jorgenson.Gluing.ExteriorTransfer
