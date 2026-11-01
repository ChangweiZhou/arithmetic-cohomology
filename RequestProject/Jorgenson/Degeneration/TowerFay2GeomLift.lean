module

public import RequestProject.Jorgenson.Degeneration.TowerFay2GeomRestrict

/-!
# Lifting reserved arcs to the plumbing fibre

`liftArc`: a reserved arc avoiding the marked chart domains of the base pair lifts to an arc of
the lifted reserved pair (same segments in the exterior charts).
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

section LiftArc2

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X]
variable (B : BaseCharts X) (τ : Parameter) {S : FiniteHolAtlas X}
variable (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
variable (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
variable (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
variable (Rv : ReservedCharts B S)
variable {r : ℝ} {hr : 1 / 4 < r} {hr1 : r < 1} (A : ArcGeom S Rv.R r hr hr1)
  (hA : Disjoint A.image (pairSources B))

include hA in
theorem lift_eq_iff (k l : Fin (A.n + 1)) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1)
    (h : ((((openAtlas (plumbingDifferentialAtlas B τ S hcharts hfirst hsecond)
      (secondLevelCharts τ Rv).exterior (secondLevelCharts τ Rv).exterior_nonempty).chart
      (Sum.inl (A.chain.index k))).symm (A.chain.curve k s) : _) : Fiber B τ) =
      ((((openAtlas (plumbingDifferentialAtlas B τ S hcharts hfirst hsecond)
      (secondLevelCharts τ Rv).exterior (secondLevelCharts τ Rv).exterior_nonempty).chart
      (Sum.inl (A.chain.index l))).symm (A.chain.curve l t) : _) : Fiber B τ)) :
    ((openAtlas S Rv.R.exterior Rv.R.exterior_nonempty).chart (A.chain.index k)).symm
        (A.chain.curve k s) =
      ((openAtlas S Rv.R.exterior Rv.R.exterior_nonempty).chart (A.chain.index l)).symm
        (A.chain.curve l t) := by
  rw [lift_pt_val B τ hcharts hfirst hsecond Rv A hA k hs,
    lift_pt_val B τ hcharts hfirst hsecond Rv A hA l ht] at h
  have h2 := congrArg Subtype.val ((exterior_openEmbedding B τ).injective h)
  apply Subtype.ext
  rw [arc_pt_val B Rv A k hs, arc_pt_val B Rv A l ht]
  exact h2

include hA in
/-- The second coordinate along the lifted arc agrees near a point with the old one. -/
theorem lift_second_eventually (k : Fin (A.n + 1)) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) :
    (fun t => (secondLevelCharts τ Rv).second ((((openAtlas
      (plumbingDifferentialAtlas B τ S hcharts hfirst hsecond)
      (secondLevelCharts τ Rv).exterior (secondLevelCharts τ Rv).exterior_nonempty).chart
      (Sum.inl (A.chain.index k))).symm (A.chain.curve k t) : _) : Fiber B τ)) =ᶠ[𝓝 t₀]
    fun t => Rv.R.second ((((openAtlas S Rv.R.exterior Rv.R.exterior_nonempty).chart
      (A.chain.index k)).symm (A.chain.curve k t) : Rv.R.exterior) : X) := by
  have hc := (A.chain.smooth k).continuous
  have h1 : ∀ᶠ t in 𝓝 t₀, A.chain.curve k t ∈ ((openAtlas
      (plumbingDifferentialAtlas B τ S hcharts hfirst hsecond)
      (secondLevelCharts τ Rv).exterior (secondLevelCharts τ Rv).exterior_nonempty).chart
      (Sum.inl (A.chain.index k))).target :=
    eventually_curve_mem hc ((liftChain B τ hcharts hfirst hsecond Rv A hA).mem k
      (by simpa only [uIcc_of_le zero_le_one] using ht₀))
  have h2 := eventually_curve_mem hc (A.chain.mem k
    (by simpa only [uIcc_of_le zero_le_one] using ht₀))
  filter_upwards [h1, h2] with t ht1 ht2
  have hF : A.chain.curve k t ∈ ((openAtlas S B.exterior B.exterior_nonempty).chart
      (A.chain.index k)).target :=
    openChart_target_subset (plumbingDifferentialAtlas B τ S hcharts hfirst hsecond)
      (secondLevelCharts τ Rv).exterior (secondLevelCharts τ Rv).exterior_nonempty _ ht1
  rw [openChart_symm_val (plumbingDifferentialAtlas B τ S hcharts hfirst hsecond)
    (secondLevelCharts τ Rv).exterior (secondLevelCharts τ Rv).exterior_nonempty _ ht1,
    openChart_symm_val S Rv.R.exterior Rv.R.exterior_nonempty _ ht2]
  change (secondLevelCharts τ Rv).second (exteriorInclusion B τ
    (((openAtlas S B.exterior B.exterior_nonempty).chart (A.chain.index k)).symm
      (A.chain.curve k t))) = _
  rw [secondLevel_second_apply, openChart_symm_val S B.exterior B.exterior_nonempty _ hF]

include hA in
theorem lift_first_eventually (k : Fin (A.n + 1)) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) :
    (fun t => (secondLevelCharts τ Rv).first ((((openAtlas
      (plumbingDifferentialAtlas B τ S hcharts hfirst hsecond)
      (secondLevelCharts τ Rv).exterior (secondLevelCharts τ Rv).exterior_nonempty).chart
      (Sum.inl (A.chain.index k))).symm (A.chain.curve k t) : _) : Fiber B τ)) =ᶠ[𝓝 t₀]
    fun t => Rv.R.first ((((openAtlas S Rv.R.exterior Rv.R.exterior_nonempty).chart
      (A.chain.index k)).symm (A.chain.curve k t) : Rv.R.exterior) : X) := by
  have hc := (A.chain.smooth k).continuous
  have h1 : ∀ᶠ t in 𝓝 t₀, A.chain.curve k t ∈ ((openAtlas
      (plumbingDifferentialAtlas B τ S hcharts hfirst hsecond)
      (secondLevelCharts τ Rv).exterior (secondLevelCharts τ Rv).exterior_nonempty).chart
      (Sum.inl (A.chain.index k))).target :=
    eventually_curve_mem hc ((liftChain B τ hcharts hfirst hsecond Rv A hA).mem k
      (by simpa only [uIcc_of_le zero_le_one] using ht₀))
  have h2 := eventually_curve_mem hc (A.chain.mem k
    (by simpa only [uIcc_of_le zero_le_one] using ht₀))
  filter_upwards [h1, h2] with t ht1 ht2
  have hF : A.chain.curve k t ∈ ((openAtlas S B.exterior B.exterior_nonempty).chart
      (A.chain.index k)).target :=
    openChart_target_subset (plumbingDifferentialAtlas B τ S hcharts hfirst hsecond)
      (secondLevelCharts τ Rv).exterior (secondLevelCharts τ Rv).exterior_nonempty _ ht1
  rw [openChart_symm_val (plumbingDifferentialAtlas B τ S hcharts hfirst hsecond)
    (secondLevelCharts τ Rv).exterior (secondLevelCharts τ Rv).exterior_nonempty _ ht1,
    openChart_symm_val S Rv.R.exterior Rv.R.exterior_nonempty _ ht2]
  change (secondLevelCharts τ Rv).first (exteriorInclusion B τ
    (((openAtlas S B.exterior B.exterior_nonempty).chart (A.chain.index k)).symm
      (A.chain.curve k t))) = _
  rw [secondLevel_first_apply, openChart_symm_val S B.exterior B.exterior_nonempty _ hF]

include hA in
theorem lift_join_deriv (j : Fin A.n) :
    deriv (transition (openAtlas (plumbingDifferentialAtlas B τ S hcharts hfirst hsecond)
        (secondLevelCharts τ Rv).exterior (secondLevelCharts τ Rv).exterior_nonempty).chart
        (Sum.inl (A.chain.index j.castSucc)) (Sum.inl (A.chain.index j.succ)))
        (A.chain.curve j.castSucc 1) =
      deriv (transition (openAtlas S Rv.R.exterior Rv.R.exterior_nonempty).chart
        (A.chain.index j.castSucc) (A.chain.index j.succ)) (A.chain.curve j.castSucc 1) := by
  have h1 : A.chain.curve j.castSucc 1 ∈ (transition (openAtlas
      (plumbingDifferentialAtlas B τ S hcharts hfirst hsecond)
      (secondLevelCharts τ Rv).exterior (secondLevelCharts τ Rv).exterior_nonempty).chart
      (Sum.inl (A.chain.index j.castSucc)) (Sum.inl (A.chain.index j.succ))).source :=
    chain_join_mem (liftChain B τ hcharts hfirst hsecond Rv A hA) j
  have h2 : A.chain.curve j.castSucc 1 ∈ (transition (openAtlas S B.exterior
      B.exterior_nonempty).chart (A.chain.index j.castSucc) (A.chain.index j.succ)).source :=
    chain_join_mem (arcExtChain B Rv A hA) j
  rw [openTransition_deriv (plumbingDifferentialAtlas B τ S hcharts hfirst hsecond)
      (secondLevelCharts τ Rv).exterior (secondLevelCharts τ Rv).exterior_nonempty
      (Sum.inl (A.chain.index j.castSucc)) (Sum.inl (A.chain.index j.succ)) h1,
    exteriorTransition_eq B τ S hcharts hfirst hsecond,
    openTransition_deriv S B.exterior B.exterior_nonempty (A.chain.index j.castSucc)
      (A.chain.index j.succ) h2,
    openTransition_deriv S Rv.R.exterior Rv.R.exterior_nonempty (A.chain.index j.castSucc)
      (A.chain.index j.succ) (chain_join_mem A.chain j)]

/-- The lifted first marked coordinate of a point of the cut segment. -/
theorem cut_first_target {x : ℝ} (hx0 : 0 ≤ x) (hxr : x < 1) : (x : ℂ) ∈ Rv.R.first.target := by
  apply Rv.R.first_disk
  simp only [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hx0]
  linarith

theorem cut_second_target {x : ℝ} (hx0 : 0 ≤ x) (hxr : x < 1) :
    (x : ℂ) ∈ Rv.R.second.target := by
  apply Rv.R.second_disk
  simp only [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hx0]
  linarith

/-- **The lift of a reserved arc avoiding the base marked domains**, as an arc of the lifted
reserved pair. -/
def liftArc : ArcGeom (plumbingDifferentialAtlas B τ S hcharts hfirst hsecond)
    (secondLevelCharts τ Rv) r hr hr1 where
  n := A.n
  chain := liftChain B τ hcharts hfirst hsecond Rv A hA
  start_eq := by
    apply Subtype.ext
    change ((((openAtlas (plumbingDifferentialAtlas B τ S hcharts hfirst hsecond)
      (secondLevelCharts τ Rv).exterior (secondLevelCharts τ Rv).exterior_nonempty).chart
      (Sum.inl (A.chain.index 0))).symm (A.chain.curve 0 0) : _) : Fiber B τ) =
      (secondLevelCharts τ Rv).second.symm r
    have hr0 : 0 < r := by linarith
    rw [lift_pt_val B τ hcharts hfirst hsecond Rv A hA 0 (by simp),
      secondLevel_second_symm B τ Rv (cut_mem_target _ Rv.R.second_disk hr0 hr1)]
    congr 1
    apply Subtype.ext
    change (S.chart (A.chain.index 0)).symm (A.chain.curve 0 0) = Rv.R.second.symm r
    rw [← arc_pt_val B Rv A 0 (by simp)]
    exact congrArg Subtype.val A.start_eq
  finish_eq := by
    apply Subtype.ext
    change ((((openAtlas (plumbingDifferentialAtlas B τ S hcharts hfirst hsecond)
      (secondLevelCharts τ Rv).exterior (secondLevelCharts τ Rv).exterior_nonempty).chart
      (Sum.inl (A.chain.index (Fin.last A.n)))).symm (A.chain.curve (Fin.last A.n) 1) : _) :
        Fiber B τ) = (secondLevelCharts τ Rv).first.symm r
    have hr0 : 0 < r := by linarith
    rw [lift_pt_val B τ hcharts hfirst hsecond Rv A hA _ (by simp),
      secondLevel_first_symm B τ Rv (cut_mem_target _ Rv.R.first_disk hr0 hr1)]
    congr 1
    apply Subtype.ext
    change (S.chart (A.chain.index (Fin.last A.n))).symm (A.chain.curve (Fin.last A.n) 1) =
      Rv.R.first.symm r
    rw [← arc_pt_val B Rv A _ (by simp)]
    exact congrArg Subtype.val A.finish_eq
  regular := A.regular
  velocity_join j := by
    change deriv (transition (openAtlas (plumbingDifferentialAtlas B τ S hcharts hfirst hsecond)
        (secondLevelCharts τ Rv).exterior (secondLevelCharts τ Rv).exterior_nonempty).chart
        (Sum.inl (A.chain.index j.castSucc)) (Sum.inl (A.chain.index j.succ)))
        (A.chain.curve j.castSucc 1) * deriv (A.chain.curve j.castSucc) 1 =
      deriv (A.chain.curve j.succ) 0
    rw [lift_join_deriv B τ hcharts hfirst hsecond Rv A hA j]
    exact A.velocity_join j
  injective k l s t hs ht h := by
    have h' := lift_eq_iff B τ hcharts hfirst hsecond Rv A hA k l (Ico_subset_Icc_self hs)
      (Ico_subset_Icc_self ht) (congrArg Subtype.val h)
    exact A.injective k l s t hs ht h'
  finish_ne k s hs h := by
    have h' := lift_eq_iff B τ hcharts hfirst hsecond Rv A hA k (Fin.last A.n)
      (Ico_subset_Icc_self hs) (by simp) (congrArg Subtype.val h)
    exact A.finish_ne k s hs h'
  start_dir := by
    obtain ⟨v, hv, hd⟩ := A.start_dir
    refine ⟨v, hv, ?_⟩
    have he := lift_second_eventually B τ hcharts hfirst hsecond Rv A hA 0 (t₀ := 0) (by simp)
    exact hd.congr_of_eventuallyEq (nhdsWithin_le_nhds he) he.eq_of_nhds
  finish_dir := by
    obtain ⟨v, hv, hd⟩ := A.finish_dir
    refine ⟨v, hv, ?_⟩
    have he := lift_first_eventually B τ hcharts hfirst hsecond Rv A hA (Fin.last A.n) (t₀ := 1)
      (by simp)
    exact hd.congr_of_eventuallyEq (nhdsWithin_le_nhds he) he.eq_of_nhds
  avoid_first x hx0 hxr hmem := by
    obtain ⟨k, t, ht, heq⟩ := mem_iUnion.mp hmem
    have h1 : ((((openAtlas (plumbingDifferentialAtlas B τ S hcharts hfirst hsecond)
      (secondLevelCharts τ Rv).exterior (secondLevelCharts τ Rv).exterior_nonempty).chart
      (Sum.inl (A.chain.index k))).symm (A.chain.curve k t) : _) : Fiber B τ) =
        (secondLevelCharts τ Rv).first.symm x :=
      (openChart_symm_val (plumbingDifferentialAtlas B τ S hcharts hfirst hsecond)
        (secondLevelCharts τ Rv).exterior (secondLevelCharts τ Rv).exterior_nonempty
        (Sum.inl (A.chain.index k)) ((liftChain B τ hcharts hfirst hsecond Rv A hA).mem k
        (by simpa only [uIcc_of_le zero_le_one] using ht))).trans heq
    rw [lift_pt_val B τ hcharts hfirst hsecond Rv A hA k ht,
      secondLevel_first_symm B τ Rv (cut_first_target B Rv hx0 (by linarith))] at h1
    have h2 : (S.chart (A.chain.index k)).symm (A.chain.curve k t) = Rv.R.first.symm x :=
      congrArg Subtype.val ((exterior_openEmbedding B τ).injective h1)
    apply A.avoid_first x hx0 hxr
    rw [← h2]
    exact mem_chainImage (toBaseChain S _ _ A.chain) k ht
  avoid_second x hx0 hxr hmem := by
    obtain ⟨k, t, ht, heq⟩ := mem_iUnion.mp hmem
    have h1 : ((((openAtlas (plumbingDifferentialAtlas B τ S hcharts hfirst hsecond)
      (secondLevelCharts τ Rv).exterior (secondLevelCharts τ Rv).exterior_nonempty).chart
      (Sum.inl (A.chain.index k))).symm (A.chain.curve k t) : _) : Fiber B τ) =
        (secondLevelCharts τ Rv).second.symm x :=
      (openChart_symm_val (plumbingDifferentialAtlas B τ S hcharts hfirst hsecond)
        (secondLevelCharts τ Rv).exterior (secondLevelCharts τ Rv).exterior_nonempty
        (Sum.inl (A.chain.index k)) ((liftChain B τ hcharts hfirst hsecond Rv A hA).mem k
        (by simpa only [uIcc_of_le zero_le_one] using ht))).trans heq
    rw [lift_pt_val B τ hcharts hfirst hsecond Rv A hA k ht,
      secondLevel_second_symm B τ Rv (cut_second_target B Rv hx0 (by linarith))] at h1
    have h2 : (S.chart (A.chain.index k)).symm (A.chain.curve k t) = Rv.R.second.symm x :=
      congrArg Subtype.val ((exterior_openEmbedding B τ).injective h1)
    apply A.avoid_second x hx0 hxr
    rw [← h2]
    exact mem_chainImage (toBaseChain S _ _ A.chain) k ht


theorem liftArc_image :
    (liftArc B τ hcharts hfirst hsecond Rv A hA).image ⊆ extSet B τ A.image :=
  arcFibChain_image B τ hcharts hfirst hsecond Rv A hA

end LiftArc2

end ArithCoh.Jorgenson.Degeneration.TowerFay2
