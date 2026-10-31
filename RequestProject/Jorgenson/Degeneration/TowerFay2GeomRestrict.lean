module

public import RequestProject.Jorgenson.Degeneration.TowerFay2GeomNeck
public import RequestProject.Jorgenson.Degeneration.KernelSewingLocal

/-!
# Restriction of loops and lifted arcs (`StepRestrict`)

* `restrictChain`, `restrictLoop`: a chain (loop) of an atlas whose point set lies in an open set
  `U` is a chain (loop) of the restricted atlas `openAtlas F U`, and reads back to itself
  (`toBaseLoop_restrictLoop`);
* point sets in the plumbing fibre: `extSet P` (the exterior points over `P`); the loops of the
  fibre marking lie in `extSet (old loop) ∪ neck` (`pushLoop`, `coreLoop`, closures), the lifted
  reserved pairs see `extSet P` in their exterior iff `P` is in the reserved exterior
  (`exteriorInclusion_mem_secondLevel_exterior`);
* `liftArc`: a reserved arc avoiding the marked chart domains of the base pair lifts to an arc of
  the lifted reserved pair (`IsLiftOf`);
* **`stepRestrict : StepRestrict`**.
-/

@[expose] public noncomputable section

open Set Topology Filter
open scoped ContDiff Manifold

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.TowerFay2

open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
  ArithCoh.Jorgenson.Degeneration.Differentials ArithCoh.Jorgenson.Degeneration.Plumbing
  ArithCoh.Jorgenson.Degeneration.IteratedPlumbing
  ArithCoh.Jorgenson.Degeneration.SpinGeometry ArithCoh.Jorgenson.Degeneration.Fay
  ArithCoh.Jorgenson.ThetaBridge ArithCoh.Jorgenson.Degeneration.FibreMarking
  ArithCoh.Jorgenson.Degeneration.PairTower ArithCoh.Jorgenson.Degeneration.MarkingLift
  ArithCoh.Jorgenson.Degeneration.KernelSewing

attribute [local instance] fiberChartedSpace

/-! ### Restricting chains and loops to an open set -/

theorem eventually_curve_mem {Y : Type*} [TopologicalSpace Y] {e : OpenPartialHomeomorph Y ℂ}
    {c : ℝ → ℂ} (hc : Continuous c) {t₀ : ℝ} (h : c t₀ ∈ e.target) :
    ∀ᶠ t in 𝓝 t₀, c t ∈ e.target :=
  hc.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds h)

section RestrictLoop

variable {M : Type} [TopologicalSpace M] {F : FiniteHolAtlas M} (U : TopologicalSpace.Opens M)
  (hU : Nonempty U)

/-- The join points of a chain lie in the transition sources. -/
theorem chain_join_mem {n : ℕ} (C : ChartChain F n) (k : Fin n) :
    C.curve k.castSucc 1 ∈ (transition F.chart (C.index k.castSucc) (C.index k.succ)).source := by
  refine ⟨C.mem _ (by simp), ?_⟩
  change (F.chart (C.index k.castSucc)).symm (C.curve k.castSucc 1) ∈ (F.chart (C.index k.succ)).source
  rw [C.join k]
  exact (F.chart _).map_target (C.mem _ (by simp))

/-- The seam point of a closed chain lies in the transition source. -/
theorem chain_seam_mem {n : ℕ} (C : ChartChain F n) (hC : C.finish = C.start) :
    C.curve (Fin.last n) 1 ∈ (transition F.chart (C.index (Fin.last n)) (C.index 0)).source := by
  refine ⟨C.mem _ (by simp), ?_⟩
  change C.finish ∈ (F.chart (C.index 0)).source
  rw [hC]
  exact (F.chart _).map_target (C.mem _ (by simp))

variable {n : ℕ} (C : ChartChain F n)
  (hC : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, (F.chart (C.index k)).symm (C.curve k t) ∈ U)

include hC in
theorem restrict_mem (k : Fin (n + 1)) {t : ℝ} (ht : t ∈ uIcc (0 : ℝ) 1) :
    C.curve k t ∈ ((openAtlas F U hU).chart (C.index k)).target := by
  rw [KernelSewing.openAtlas_target]
  exact ⟨C.mem k ht, hC k t (by simpa only [uIcc_of_le zero_le_one] using ht)⟩

/-- **A chain inside `U`, as a chain of the restricted atlas.** -/
def restrictChain : ChartChain (openAtlas F U hU) n where
  index := C.index
  curve := C.curve
  smooth := C.smooth
  mem k t ht := restrict_mem U hU C hC k ht
  join k := by
    apply Subtype.ext
    rw [openChart_symm_val F U hU _ (restrict_mem U hU C hC _ (by simp)),
      openChart_symm_val F U hU _ (restrict_mem U hU C hC _ (by simp))]
    exact C.join k

theorem toBaseChain_restrictChain : toBaseChain F U hU (restrictChain U hU C hC) = C := rfl

include hC in
theorem restrictChain_val (k : Fin (n + 1)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ((((openAtlas F U hU).chart (C.index k)).symm (C.curve k t) : U) : M) =
      (F.chart (C.index k)).symm (C.curve k t) :=
  openChart_symm_val F U hU _ (restrict_mem U hU C hC k (by simpa only [uIcc_of_le zero_le_one]
    using ht))

end RestrictLoop

section RestrictLoop2

variable {M : Type} [TopologicalSpace M] {F : FiniteHolAtlas M} (U : TopologicalSpace.Opens M)
  (hU : Nonempty U) (γ : ArithCoh.Theta.EmbeddedLoop F)
  (hγ : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, (F.chart (γ.chain.index k)).symm (γ.chain.curve k t) ∈ U)

/-- **An embedded loop inside `U`, as an embedded loop of the restricted atlas.** -/
def restrictLoop : ArithCoh.Theta.EmbeddedLoop (openAtlas F U hU) where
  len := γ.len
  chain := restrictChain U hU γ.chain hγ
  closed := by
    apply Subtype.ext
    change ((((openAtlas F U hU).chart (γ.chain.index (Fin.last γ.len))).symm
      (γ.chain.curve (Fin.last γ.len) 1) : U) : M) =
      ((((openAtlas F U hU).chart (γ.chain.index 0)).symm (γ.chain.curve 0 0) : U) : M)
    rw [restrictChain_val U hU γ.chain hγ _ (by simp), restrictChain_val U hU γ.chain hγ _ (by simp)]
    exact γ.closed
  regular := γ.regular
  velocity_join k := by
    have hz := chain_join_mem (restrictChain U hU γ.chain hγ) k
    rw [openTransition_deriv F U hU _ _ hz]
    exact γ.velocity_join k
  velocity_seam := by
    have hcl : (restrictChain U hU γ.chain hγ).finish = (restrictChain U hU γ.chain hγ).start := by
      apply Subtype.ext
      change ((((openAtlas F U hU).chart (γ.chain.index (Fin.last γ.len))).symm
        (γ.chain.curve (Fin.last γ.len) 1) : U) : M) =
        ((((openAtlas F U hU).chart (γ.chain.index 0)).symm (γ.chain.curve 0 0) : U) : M)
      rw [restrictChain_val U hU γ.chain hγ _ (by simp),
        restrictChain_val U hU γ.chain hγ _ (by simp)]
      exact γ.closed
    have hz := chain_seam_mem (restrictChain U hU γ.chain hγ) hcl
    rw [openTransition_deriv F U hU _ _ hz]
    exact γ.velocity_seam
  injective k l s t hs ht h := by
    have h' := congrArg Subtype.val h
    change ((((openAtlas F U hU).chart (γ.chain.index k)).symm (γ.chain.curve k s) : U) : M) =
      ((((openAtlas F U hU).chart (γ.chain.index l)).symm (γ.chain.curve l t) : U) : M) at h'
    rw [restrictChain_val U hU γ.chain hγ _ (Ico_subset_Icc_self hs),
      restrictChain_val U hU γ.chain hγ _ (Ico_subset_Icc_self ht)] at h'
    exact γ.injective k l s t hs ht h'

theorem toBaseLoop_restrictLoop : toBaseLoop F U hU (restrictLoop U hU γ hγ) = γ := rfl

end RestrictLoop2

/-! ### Point sets of the plumbing fibre -/

section Sets

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X]
variable (B : BaseCharts X) (τ : Parameter) {S : FiniteHolAtlas X}
variable (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
variable (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
variable (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)

/-- The exterior points of the fibre over a set `P` of the base. -/
def extSet (P : Set X) : Set (Fiber B τ) := exteriorInclusion B τ '' {y | (y : X) ∈ P}

theorem extSet_mono {P Q : Set X} (h : P ⊆ Q) : extSet B τ P ⊆ extSet B τ Q := by
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨y, h hy, rfl⟩

theorem disjoint_extSet {P Q : Set X} (h : Disjoint P Q) :
    Disjoint (extSet B τ P) (extSet B τ Q) := by
  rw [Set.disjoint_left]
  rintro _ ⟨y, hy, rfl⟩ ⟨y', hy', he⟩
  have := (exterior_openEmbedding B τ).injective he
  subst this
  exact Set.disjoint_left.mp h hy hy'

theorem disjoint_extSet_neck {P : Set X} (h : Disjoint P (pairSources B)) :
    Disjoint (extSet B τ P) (Set.range (neckInclusion B τ)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨y, hy, rfl⟩ ⟨z, hz⟩
  have hh := (OpenGluing.left_eq_right (overlap B τ) y z).mp hz.symm
  rw [overlap_source] at hh
  rcases hh.1 with h1 | h1
  · exact Set.disjoint_left.mp h hy (Or.inl (firstBranch_source B τ y h1).1)
  · exact Set.disjoint_left.mp h hy (Or.inr (secondBranch_source B τ y h1).1)

/-- A set disjoint from the marked chart domains lies in the exterior. -/
theorem subset_exterior_of_disjoint {P : Set X} (h : Disjoint P (pairSources B)) :
    P ⊆ (B.exterior : Set X) := by
  intro x hx hd
  rcases hd with hd | hd
  · exact Set.disjoint_left.mp h hx (Or.inl (deletedDisk_subset_source _ B.first_disk hd))
  · exact Set.disjoint_left.mp h hx (Or.inr (deletedDisk_subset_source _ B.second_disk hd))

theorem extSet_subset_secondLevel_exterior (Rv : ReservedCharts B S) {P : Set X}
    (h : P ⊆ (Rv.R.exterior : Set X)) :
    extSet B τ P ⊆ ((secondLevelCharts τ Rv).exterior : Set (Fiber B τ)) := by
  rintro _ ⟨y, hy, rfl⟩
  exact (exteriorInclusion_mem_secondLevel_exterior τ Rv y).mpr (h hy)

/-- The domains of the lifted reserved charts are the exterior points over the reserved
domains. -/
theorem secondLevel_sources (Rv : ReservedCharts B S) :
    pairSources (secondLevelCharts τ Rv) = extSet B τ (pairSources Rv.R) := by
  rw [pairSources, secondLevelCharts_first, secondLevelCharts_second,
    differentialChart_inl_source, differentialChart_inl_source, Rv.hr₁, Rv.hr₂, extSet,
    ← Set.image_union]
  rfl

/-- The point set of a chain of the exterior atlas. -/
theorem chainImage_toBaseChain_subset {U : TopologicalSpace.Opens X} {hU : Nonempty U} {n : ℕ}
    (C : ChartChain (openAtlas S U hU) n) : chainImage (toBaseChain S U hU C) ⊆ (U : Set X) := by
  intro p hp
  obtain ⟨k, t, ht, rfl⟩ := mem_iUnion.mp hp
  change (S.chart (C.index k)).symm (C.curve k t) ∈ U
  rw [← openChart_symm_val S U hU _ (C.mem k (by simpa only [uIcc_of_le zero_le_one] using ht))]
  exact (((openAtlas S U hU).chart (C.index k)).symm (C.curve k t)).property

theorem mem_chainImage {M : Type} [TopologicalSpace M] {F : FiniteHolAtlas M} {n : ℕ}
    (C : ChartChain F n) (k : Fin (n + 1)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (F.chart (C.index k)).symm (C.curve k t) ∈ chainImage C :=
  mem_iUnion.mpr ⟨k, t, ht, rfl⟩

theorem pts_of_chainImage {M : Type} [TopologicalSpace M] {F : FiniteHolAtlas M} {n : ℕ}
    (C : ChartChain F n) {P : Set M} (h : chainImage C ⊆ P) :
    ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, (F.chart (C.index k)).symm (C.curve k t) ∈ P :=
  fun k _ ht => h (mem_chainImage C k ht)

/-- The pushed chain lies over the base chain. -/
theorem chainImage_exteriorChartChain {n : ℕ}
    (C : ChartChain (openAtlas S B.exterior B.exterior_nonempty) n) :
    chainImage (exteriorChartChain τ hcharts hfirst hsecond C) ⊆
      extSet B τ (chainImage (toBaseChain S B.exterior B.exterior_nonempty C)) := by
  intro p hp
  obtain ⟨k, t, ht, rfl⟩ := mem_iUnion.mp hp
  refine ⟨((openAtlas S B.exterior B.exterior_nonempty).chart (C.index k)).symm (C.curve k t),
    ?_, rfl⟩
  change ((((openAtlas S B.exterior B.exterior_nonempty).chart (C.index k)).symm (C.curve k t) :
    B.exterior) : X) ∈ chainImage (toBaseChain S B.exterior B.exterior_nonempty C)
  rw [openChart_symm_val S _ _ _ (C.mem k (by simpa only [uIcc_of_le zero_le_one] using ht))]
  exact mem_chainImage (toBaseChain S B.exterior B.exterior_nonempty C) k ht

/-- The neck chart lives on the neck. -/
theorem neck_chart_source :
    ((plumbingDifferentialAtlas B τ S hcharts hfirst hsecond).chart (Sum.inr ())).source ⊆
      Set.range (neckInclusion B τ) := by
  intro p hp
  change p ∈ ((τ.neck.openPartialHomeomorphSubtypeCoe τ.neck_nonempty).lift_openEmbedding
    (neck_openEmbedding B τ)).source at hp
  rw [OpenPartialHomeomorph.lift_openEmbedding_source] at hp
  obtain ⟨z, -, rfl⟩ := hp
  exact ⟨z, rfl⟩

/-- Points of a neck segment of a chain lie on the neck. -/
theorem neck_segment_mem {n : ℕ} (C : ChartChain (plumbingDifferentialAtlas B τ S hcharts hfirst
    hsecond) n) (k : Fin (n + 1)) (hk : C.index k = Sum.inr ()) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ((plumbingDifferentialAtlas B τ S hcharts hfirst hsecond).chart (C.index k)).symm
      (C.curve k t) ∈ Set.range (neckInclusion B τ) := by
  apply neck_chart_source B τ hcharts hfirst hsecond
  rw [← hk]
  exact (_ : OpenPartialHomeomorph _ ℂ).map_target
    (C.mem k (by simpa only [uIcc_of_le zero_le_one] using ht))

/-- Points of an exterior segment of a fibre chain. -/
theorem ext_segment_val {n : ℕ} (C : ChartChain (plumbingDifferentialAtlas B τ S hcharts hfirst
    hsecond) n) (k : Fin (n + 1)) (i : S.ι) (hk : C.index k = Sum.inl i) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ y : B.exterior, ((plumbingDifferentialAtlas B τ S hcharts hfirst hsecond).chart
      (C.index k)).symm (C.curve k t) = exteriorInclusion B τ y ∧
      (y : X) = (S.chart i).symm (C.curve k t) := by
  have hm := C.mem k (by simpa only [uIcc_of_le zero_le_one] using ht)
  rw [hk] at hm ⊢
  refine ⟨((openAtlas S B.exterior B.exterior_nonempty).chart i).symm (C.curve k t), rfl, ?_⟩
  exact openChart_symm_val S _ _ _ hm

/-- The core circle lies on the neck. -/
theorem chainImage_coreLoop :
    chainImage (coreLoop B τ S hcharts hfirst hsecond).chain ⊆ Set.range (neckInclusion B τ) := by
  intro p hp
  obtain ⟨k, t, ht, rfl⟩ := mem_iUnion.mp hp
  exact neck_segment_mem B τ hcharts hfirst hsecond _ k rfl ht

end Sets

/-! ### Closures lie over their arc and the neck -/

section ClosureImage

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] [CompactSpace X]
  [IsManifold complexModel ∞ X]
variable {S : FiniteHolAtlas X} {R : BaseCharts X} {r₁ r₂ : S.ι}
variable (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
variable (hr₁ : S.chart r₁ = R.first) (hr₂ : S.chart r₂ = R.second) (τ : Parameter)

theorem chainImage_closes_aux {n len : ℕ}
    (C : ChartChain (openAtlas S R.exterior R.exterior_nonempty) n)
    (D : ChartChain (pairFib hcharts hr₁ hr₂ τ) len) (h : len = n + 1)
    (hseg : ∀ k : Fin (n + 1),
      D.index (Fin.cast (congrArg (· + 1) h.symm) k.castSucc) = Sum.inl (C.index k) ∧
        D.curve (Fin.cast (congrArg (· + 1) h.symm) k.castSucc) = C.curve k)
    (hlast : D.index (Fin.cast (congrArg (· + 1) h.symm) (Fin.last (n + 1))) = Sum.inr ()) :
    chainImage D ⊆ extSet R τ (chainImage (toBaseChain S R.exterior R.exterior_nonempty C)) ∪
      Set.range (neckInclusion R τ) := by
  subst h
  simp only [Fin.cast_eq_self] at hseg hlast
  intro p hp
  obtain ⟨k, t, ht, rfl⟩ := mem_iUnion.mp hp
  induction k using Fin.lastCases with
  | last => exact Or.inr (neck_segment_mem R τ hcharts _ _ D _ hlast ht)
  | cast j =>
    left
    obtain ⟨y, hy, hyv⟩ := ext_segment_val R τ hcharts (hr₁ ▸ hcharts r₁) (hr₂ ▸ hcharts r₂) D _
      _ (hseg j).1 ht
    refine ⟨y, ?_, hy.symm⟩
    change (y : X) ∈ chainImage (toBaseChain S R.exterior R.exterior_nonempty C)
    rw [hyv, (hseg j).2]
    exact mem_chainImage (toBaseChain S R.exterior R.exterior_nonempty C) j ht

/-- **A neck closure of an arc lies over the arc and the neck.** -/
theorem chainImage_closes {r : ℝ} {hr : 1 / 4 < r} {hr1 : r < 1} (A : ArcGeom S R r hr hr1)
    (bNew : ArithCoh.Theta.EmbeddedLoop (pairFib hcharts hr₁ hr₂ τ))
    (hb : Closes hcharts hr₁ hr₂ A τ bNew) :
    loopImage bNew ⊆ extSet R τ A.image ∪ Set.range (neckInclusion R τ) := by
  obtain ⟨h, hseg, hlast, -⟩ := hb
  exact chainImage_closes_aux hcharts hr₁ hr₂ τ A.chain bNew.chain h hseg hlast

end ClosureImage

/-! ### Lifting a reserved arc to the fibre -/

section LiftArc

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X]
variable (B : BaseCharts X) (τ : Parameter) {S : FiniteHolAtlas X}
variable (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
variable (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
variable (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
variable (Rv : ReservedCharts B S)

theorem reserved_first_source_ext : Rv.R.first.source ⊆ (B.exterior : Set X) :=
  source_subset_exterior B _ Rv.first_first Rv.first_second

theorem reserved_second_source_ext : Rv.R.second.source ⊆ (B.exterior : Set X) :=
  source_subset_exterior B _ Rv.second_first Rv.second_second

theorem secondLevel_first_apply (y : B.exterior) :
    (secondLevelCharts τ Rv).first (exteriorInclusion B τ y) = Rv.R.first y := by
  rw [secondLevelCharts_first]
  simp only [differentialChart, liftedChart]
  rw [OpenPartialHomeomorph.lift_openEmbedding_apply, ← Rv.hr₁]
  rfl

theorem secondLevel_second_apply (y : B.exterior) :
    (secondLevelCharts τ Rv).second (exteriorInclusion B τ y) = Rv.R.second y := by
  rw [secondLevelCharts_second]
  simp only [differentialChart, liftedChart]
  rw [OpenPartialHomeomorph.lift_openEmbedding_apply, ← Rv.hr₂]
  rfl

theorem secondLevel_first_symm {x : ℂ} (hx : x ∈ Rv.R.first.target) :
    (secondLevelCharts τ Rv).first.symm x = exteriorInclusion B τ
      ⟨Rv.R.first.symm x, reserved_first_source_ext B Rv (Rv.R.first.map_target hx)⟩ := by
  rw [secondLevelCharts_first]
  change exteriorInclusion B τ (((S.chart Rv.r₁).subtypeRestr B.exterior_nonempty).symm x) = _
  congr 1
  apply Subtype.ext
  have hxt : x ∈ ((S.chart Rv.r₁).subtypeRestr B.exterior_nonempty).target := by
    rw [subtypeRestr_target_eq, Rv.hr₁]
    exact ⟨hx, reserved_first_source_ext B Rv (Rv.R.first.map_target hx)⟩
  exact ((S.chart Rv.r₁).subtypeRestr_symm_apply B.exterior_nonempty hxt).trans (by rw [Rv.hr₁])

theorem secondLevel_second_symm {x : ℂ} (hx : x ∈ Rv.R.second.target) :
    (secondLevelCharts τ Rv).second.symm x = exteriorInclusion B τ
      ⟨Rv.R.second.symm x, reserved_second_source_ext B Rv (Rv.R.second.map_target hx)⟩ := by
  rw [secondLevelCharts_second]
  change exteriorInclusion B τ (((S.chart Rv.r₂).subtypeRestr B.exterior_nonempty).symm x) = _
  congr 1
  apply Subtype.ext
  have hxt : x ∈ ((S.chart Rv.r₂).subtypeRestr B.exterior_nonempty).target := by
    rw [subtypeRestr_target_eq, Rv.hr₂]
    exact ⟨hx, reserved_second_source_ext B Rv (Rv.R.second.map_target hx)⟩
  exact ((S.chart Rv.r₂).subtypeRestr_symm_apply B.exterior_nonempty hxt).trans (by rw [Rv.hr₂])

variable {r : ℝ} {hr : 1 / 4 < r} {hr1 : r < 1} (A : ArcGeom S Rv.R r hr hr1)
  (hA : Disjoint A.image (pairSources B))

theorem arc_pt_val (k : Fin (A.n + 1)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ((((openAtlas S Rv.R.exterior Rv.R.exterior_nonempty).chart (A.chain.index k)).symm
      (A.chain.curve k t) : Rv.R.exterior) : X) = (S.chart (A.chain.index k)).symm (A.chain.curve k t) :=
  openChart_symm_val S _ _ _ (A.chain.mem k (by simpa only [uIcc_of_le zero_le_one] using ht))

include hA in
theorem arc_image_ext : A.image ⊆ (B.exterior : Set X) := subset_exterior_of_disjoint B hA

/-- The arc, re-read in the exterior of the base pair. -/
def arcExtChain : ChartChain (openAtlas S B.exterior B.exterior_nonempty) A.n :=
  restrictChain B.exterior B.exterior_nonempty
    (toBaseChain S Rv.R.exterior Rv.R.exterior_nonempty A.chain)
    (pts_of_chainImage _ (arc_image_ext B Rv A hA))

/-- The arc pushed into the fibre. -/
def arcFibChain : ChartChain (plumbingDifferentialAtlas B τ S hcharts hfirst hsecond) A.n :=
  exteriorChartChain τ hcharts hfirst hsecond (arcExtChain B Rv A hA)

theorem arcFibChain_image :
    chainImage (arcFibChain B τ hcharts hfirst hsecond Rv A hA) ⊆ extSet B τ A.image :=
  chainImage_exteriorChartChain B τ hcharts hfirst hsecond _

theorem arcFibChain_pts : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1,
    ((plumbingDifferentialAtlas B τ S hcharts hfirst hsecond).chart
      ((arcFibChain B τ hcharts hfirst hsecond Rv A hA).index k)).symm
      ((arcFibChain B τ hcharts hfirst hsecond Rv A hA).curve k t) ∈
      ((secondLevelCharts τ Rv).exterior : Set (Fiber B τ)) :=
  pts_of_chainImage _ ((arcFibChain_image B τ hcharts hfirst hsecond Rv A hA).trans
    (extSet_subset_secondLevel_exterior B τ Rv (chainImage_toBaseChain_subset _)))

/-- **The lifted chain** in the exterior of the lifted pair. -/
def liftChain : ChartChain (openAtlas (plumbingDifferentialAtlas B τ S hcharts hfirst hsecond)
    (secondLevelCharts τ Rv).exterior (secondLevelCharts τ Rv).exterior_nonempty) A.n :=
  restrictChain _ _ (arcFibChain B τ hcharts hfirst hsecond Rv A hA)
    (arcFibChain_pts B τ hcharts hfirst hsecond Rv A hA)

include hA in
theorem arcExt_mem (k : Fin (A.n + 1)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    A.chain.curve k t ∈ ((openAtlas S B.exterior B.exterior_nonempty).chart
      (A.chain.index k)).target :=
  (arcExtChain B Rv A hA).mem k (by simpa only [uIcc_of_le zero_le_one] using ht)

include hA in
theorem arc_pt_ext (k : Fin (A.n + 1)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (S.chart (A.chain.index k)).symm (A.chain.curve k t) ∈ (B.exterior : Set X) :=
  arc_image_ext B Rv A hA (mem_chainImage (toBaseChain S _ _ A.chain) k ht)

include hA in
/-- A point of the lifted chain, in the fibre. -/
theorem lift_pt_val (k : Fin (A.n + 1)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ((((openAtlas (plumbingDifferentialAtlas B τ S hcharts hfirst hsecond)
      (secondLevelCharts τ Rv).exterior (secondLevelCharts τ Rv).exterior_nonempty).chart
      (Sum.inl (A.chain.index k))).symm (A.chain.curve k t) : _) : Fiber B τ) =
      exteriorInclusion B τ ⟨(S.chart (A.chain.index k)).symm (A.chain.curve k t),
        arc_pt_ext B Rv A hA k ht⟩ := by
  have h1 := restrictChain_val _ (secondLevelCharts τ Rv).exterior_nonempty (arcFibChain B τ hcharts hfirst hsecond Rv A hA)
    (arcFibChain_pts B τ hcharts hfirst hsecond Rv A hA) k ht
  refine h1.trans ?_
  change exteriorInclusion B τ (((openAtlas S B.exterior B.exterior_nonempty).chart
    (A.chain.index k)).symm (A.chain.curve k t)) = _
  congr 1
  exact Subtype.ext (openChart_symm_val S _ _ _ (arcExt_mem B Rv A hA k ht))

end LiftArc

end ArithCoh.Jorgenson.Degeneration.TowerFay2
