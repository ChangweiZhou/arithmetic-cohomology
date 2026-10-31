module

public import RequestProject.Jorgenson.Degeneration.TowerFay2GeomClose
public import RequestProject.Jorgenson.Degeneration.TowerFay2GeomArcProps

/-!
# Spin evenness of the lifted arcs (`StepArcSpin`)

Let `A` be a reserved arc of a level (pair `Rv`), avoiding the marked chart domains of the base
pair `B`, and let `A'` be a lift of `A` to the fibre `Y = Fiber B τ` (an arc of the lifted pair
`R' = secondLevelCharts τ Rv` with the same segments). A neck closure `bNew'` of `A'` on the
second-level fibre `Fiber R' τ'` (`τ'` real positive) has

* the same curves as the neck closure `phiLoop` of `A` (same reparametrization `φ`) on the
  first-level fibre `Fiber Rv.R τ'`; its C¹ conditions transfer, since the chart transitions to
  the neck agree near the cut points (`trans_first_eventuallyEq`, `trans_second_eventuallyEq`);
* the same spin cocycle values at all junctions: on exterior charts both plumbed spin structures
  are `Q` (`plumbingSpinCocycle_coeff_exterior`, twice for the second level), and across the neck
  both clutchings are `Q.change · rᵢ` (resp. `R.second · / neckSpinRoot τ'`), the lifted marked
  charts reading `Rv`'s (`secondLevel_first_apply`, `secondLevel_second_apply`).

Hence the spin values agree (`spin_transfer`) and spin evenness lifts (`arcSpinEven_lift`), which
proves **`stepArcSpin : StepArcSpin`** and, with the other geometric residuals,
**`stepResiduals_of_analytic : LevelAnalytic2 → LiftBilinearMarked → StepResiduals`**.
-/

@[expose] public noncomputable section

open Set Topology Filter
open scoped ContDiff Manifold ComplexOrder

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.TowerFay2

open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
  ArithCoh.Jorgenson.Degeneration.Differentials ArithCoh.Jorgenson.Degeneration.Plumbing
  ArithCoh.Jorgenson.Degeneration.IteratedPlumbing
  ArithCoh.Jorgenson.Degeneration.SpinGeometry ArithCoh.Jorgenson.Degeneration.Fay
  ArithCoh.Jorgenson.ThetaBridge ArithCoh.Jorgenson.Degeneration.FibreMarking
  ArithCoh.Jorgenson.Degeneration.PairTower ArithCoh.Jorgenson.Degeneration.MarkingLift
  ArithCoh.Jorgenson.Degeneration.KernelSewing ArithCoh.Jorgenson.Degeneration.PairZero

attribute [local instance] fiberChartedSpace


/-! ### Spin cocycle values across the neck -/

section Coeff

variable {Z : Type} [TopologicalSpace Z] [T2Space Z] [ChartedSpace ℂ Z] [CompactSpace Z]
variable {S' : FiniteHolAtlas Z} {R : BaseCharts Z} {r₁ r₂ : S'.ι}
variable (hch : ∀ i, S'.chart i ∈ complexGroupoid.maximalAtlas Z)
variable (hr₁ : S'.chart r₁ = R.first) (hr₂ : S'.chart r₂ = R.second) (P' : SpinAtlas S')
  (τ' : Parameter)

/-- The spin cocycle from an exterior chart to the neck, at a point of the first branch. -/
theorem coeff_inl_inr_first (i : S'.ι) {w : ℂ}
    (hw : w ∈ ((openAtlas S' R.exterior R.exterior_nonempty).chart i).target)
    (hx : ((openAtlas S' R.exterior R.exterior_nonempty).chart i).symm w ∈
      (firstBranch R τ').source) :
    (spinCocycle (plumbingSpinAtlas R τ' S' P' r₁ r₂ hr₁ hr₂ hch)).coeff (Sum.inl i) (Sum.inr ())
      w = (P'.change i r₁ (((openAtlas S' R.exterior R.exterior_nonempty).chart i).symm w :
        Z))⁻¹ := by
  set x := ((openAtlas S' R.exterior R.exterior_nonempty).chart i).symm w
  set F := pairFib hch hr₁ hr₂ τ'
  have hp1 : (F.chart (Sum.inl i)).symm w ∈ (F.chart (Sum.inl i)).source :=
    (F.chart (Sum.inl i)).map_target hw
  have hp2 : (F.chart (Sum.inl i)).symm w ∈ (F.chart (Sum.inr ())).source := by
    rw [pairFib_inl_symm, glue_first R τ' _ hx]
    exact pairFib_neck_mem_source hch hr₁ hr₂ τ' _
  have hsrc : w ∈ (transition F.chart (Sum.inl i) (Sum.inr ())).source := ⟨hw, hp2⟩
  rw [show (spinCocycle (plumbingSpinAtlas R τ' S' P' r₁ r₂ hr₁ hr₂ hch)).coeff (Sum.inl i)
      (Sum.inr ()) w = plumbingSpinChange R τ' S' P' r₁ r₂ hr₁ hr₂ (Sum.inr ()) (Sum.inl i)
        ((F.chart (Sum.inl i)).symm w) from spinLineCoeff_of_mem _ _ _ hsrc]
  have hcomp := plumbingSpinChange_comp R τ' S' P' r₁ r₂ hr₁ hr₂ (Sum.inl i) (Sum.inr ())
    (Sum.inl i) ((F.chart (Sum.inl i)).symm w) ⟨⟨hp1, hp2⟩, hp1⟩
  rw [plumbingSpinChange_self R τ' S' P' r₁ r₂ hr₁ hr₂ _ _ hp1] at hcomp
  rw [eq_inv_of_mul_eq_one_left hcomp]
  congr 1
  rw [pairFib_inl_symm, plumbingSpinChange_neck R τ' S' P' r₁ r₂ hr₁ hr₂ i x
    (by rw [overlap_source]; exact Or.inl hx), spinClutching_first _ _ _ _ _ _ _ _ hx]

/-- The spin cocycle from the neck to an exterior chart, at a point of the second branch. -/
theorem coeff_inr_inl_second (i : S'.ι) {z : ℂ} (hz : z ∈ τ'.neck) (x : R.exterior)
    (hxz : ((pairFib hch hr₁ hr₂ τ').chart (Sum.inr ())).symm z = exteriorInclusion R τ' x)
    (hxs : x ∈ (secondBranch R τ').source) (hxi : (x : Z) ∈ (S'.chart i).source) :
    (spinCocycle (plumbingSpinAtlas R τ' S' P' r₁ r₂ hr₁ hr₂ hch)).coeff (Sum.inr ()) (Sum.inl i)
      z = (R.second x / neckSpinRoot τ') * P'.change i r₂ (x : Z) := by
  set F := pairFib hch hr₁ hr₂ τ'
  have hsrc : z ∈ (transition F.chart (Sum.inr ()) (Sum.inl i)).source := by
    refine ⟨pairFib_inr_target hch hr₁ hr₂ τ' hz, ?_⟩
    change (F.chart (Sum.inr ())).symm z ∈ (F.chart (Sum.inl i)).source
    rw [hxz]
    change exteriorInclusion R τ' x ∈ (((S'.chart i).subtypeRestr R.exterior_nonempty).lift_openEmbedding
      (exterior_openEmbedding R τ')).source
    rw [OpenPartialHomeomorph.lift_openEmbedding_source, OpenPartialHomeomorph.subtypeRestr_source]
    exact ⟨x, hxi, rfl⟩
  rw [show (spinCocycle (plumbingSpinAtlas R τ' S' P' r₁ r₂ hr₁ hr₂ hch)).coeff (Sum.inr ())
      (Sum.inl i) z = plumbingSpinChange R τ' S' P' r₁ r₂ hr₁ hr₂ (Sum.inl i) (Sum.inr ())
        ((F.chart (Sum.inr ())).symm z) from spinLineCoeff_of_mem _ _ _ hsrc, hxz,
    plumbingSpinChange_neck R τ' S' P' r₁ r₂ hr₁ hr₂ i x
      (by rw [overlap_source]; exact Or.inr hxs), spinClutching_second _ _ _ _ _ _ _ _ hxs]

end Coeff

section Transfer

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
variable (B : BaseCharts X) (τ : Parameter) {S : FiniteHolAtlas X}
variable {e₁ e₂ : S.ι} (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
variable (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
variable (Rv : ReservedCharts B S) (τ' : Parameter)

/-- The fibre atlas of the first plumbing. -/
abbrev fibY : FiniteHolAtlas (Fiber B τ) :=
  plumbingDifferentialAtlas B τ S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂)

theorem fibY_charts : ∀ i, (fibY B τ he₁ he₂ hcharts).chart i ∈
    complexGroupoid.maximalAtlas (Fiber B τ) :=
  plumbingDifferentialAtlas_charts B τ (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) S hcharts

/-- The second-level fibre atlas (plumbing the lifted reserved pair). -/
abbrev fib2 : FiniteHolAtlas (Fiber (secondLevelCharts τ Rv) τ') :=
  pairFib (S := fibY B τ he₁ he₂ hcharts) (r₁ := Sum.inl Rv.r₁) (r₂ := Sum.inl Rv.r₂)
    (fibY_charts B τ he₁ he₂ hcharts) rfl rfl τ'

/-- The first-level fibre atlas at the reserved pair. -/
abbrev fib1 : FiniteHolAtlas (Fiber Rv.R τ') := pairFib hcharts Rv.hr₁ Rv.hr₂ τ'

variable {r : ℝ} {hr : 1 / 4 < r} {hr1 : r < 1} (A : ArcGeom S Rv.R r hr hr1)
  (hA : Disjoint A.image (pairSources B))

/-- Near a point where both readings lie in the first branches, the transitions to the neck
agree. -/
theorem trans_first_eventuallyEq (i : S.ι) {w : ℂ}
    (hw1 : w ∈ ((openAtlas S Rv.R.exterior Rv.R.exterior_nonempty).chart i).target)
    (hw2 : w ∈ ((openAtlas (fibY B τ he₁ he₂ hcharts) (secondLevelCharts τ Rv).exterior
      (secondLevelCharts τ Rv).exterior_nonempty).chart (Sum.inl i)).target)
    (hb1 : ((openAtlas S Rv.R.exterior Rv.R.exterior_nonempty).chart i).symm w ∈
      (firstBranch Rv.R τ').source)
    (hb2 : ((openAtlas (fibY B τ he₁ he₂ hcharts) (secondLevelCharts τ Rv).exterior
      (secondLevelCharts τ Rv).exterior_nonempty).chart (Sum.inl i)).symm w ∈
      (firstBranch (secondLevelCharts τ Rv) τ').source) :
    (transition (fib1 B hcharts Rv τ').chart (Sum.inl i) (Sum.inr ()) : ℂ → ℂ) =ᶠ[𝓝 w]
      transition (fib2 B τ he₁ he₂ hcharts Rv τ').chart (Sum.inl (Sum.inl i)) (Sum.inr ()) := by
  set e1 := (openAtlas S Rv.R.exterior Rv.R.exterior_nonempty).chart i
  set e2 := (openAtlas (fibY B τ he₁ he₂ hcharts) (secondLevelCharts τ Rv).exterior
      (secondLevelCharts τ Rv).exterior_nonempty).chart (Sum.inl i)
  have ht1 : ∀ᶠ z in 𝓝 w, z ∈ e1.target := e1.open_target.mem_nhds hw1
  have ht2 : ∀ᶠ z in 𝓝 w, z ∈ e2.target := e2.open_target.mem_nhds hw2
  have hb1' : ∀ᶠ z in 𝓝 w, e1.symm z ∈ (firstBranch Rv.R τ').source :=
    (e1.continuousAt_symm hw1).preimage_mem_nhds ((firstBranch Rv.R τ').open_source.mem_nhds hb1)
  have hb2' : ∀ᶠ z in 𝓝 w, e2.symm z ∈ (firstBranch (secondLevelCharts τ Rv) τ').source :=
    (e2.continuousAt_symm hw2).preimage_mem_nhds
      ((firstBranch (secondLevelCharts τ Rv) τ').open_source.mem_nhds hb2)
  filter_upwards [ht1, ht2, hb1', hb2'] with z hz1 hz2 hz3 hz4
  have hzB : z ∈ ((openAtlas S B.exterior B.exterior_nonempty).chart i).target :=
    openChart_target_subset (fibY B τ he₁ he₂ hcharts) _ _ _ hz2
  change (fib1 B hcharts Rv τ').chart (Sum.inr ()) (exteriorInclusion Rv.R τ' (e1.symm z)) =
    (fib2 B τ he₁ he₂ hcharts Rv τ').chart (Sum.inr ())
      (exteriorInclusion (secondLevelCharts τ Rv) τ' (e2.symm z))
  rw [pairFib_inr_first hcharts Rv.hr₁ Rv.hr₂ τ' _ hz3,
    pairFib_inr_first (fibY_charts B τ he₁ he₂ hcharts) rfl rfl τ' _ hz4,
    openChart_symm_val (fibY B τ he₁ he₂ hcharts) _ _ _ hz2]
  change Rv.R.first _ = (secondLevelCharts τ Rv).first (exteriorInclusion B τ
    (((openAtlas S B.exterior B.exterior_nonempty).chart i).symm z))
  rw [secondLevel_first_apply, openChart_symm_val S _ _ _ hz1, openChart_symm_val S _ _ _ hzB]

theorem trans_second_eventuallyEq (i : S.ι) {w : ℂ}
    (hw1 : w ∈ ((openAtlas S Rv.R.exterior Rv.R.exterior_nonempty).chart i).target)
    (hw2 : w ∈ ((openAtlas (fibY B τ he₁ he₂ hcharts) (secondLevelCharts τ Rv).exterior
      (secondLevelCharts τ Rv).exterior_nonempty).chart (Sum.inl i)).target)
    (hb1 : ((openAtlas S Rv.R.exterior Rv.R.exterior_nonempty).chart i).symm w ∈
      (secondBranch Rv.R τ').source)
    (hb2 : ((openAtlas (fibY B τ he₁ he₂ hcharts) (secondLevelCharts τ Rv).exterior
      (secondLevelCharts τ Rv).exterior_nonempty).chart (Sum.inl i)).symm w ∈
      (secondBranch (secondLevelCharts τ Rv) τ').source) :
    (transition (fib1 B hcharts Rv τ').chart (Sum.inl i) (Sum.inr ()) : ℂ → ℂ) =ᶠ[𝓝 w]
      transition (fib2 B τ he₁ he₂ hcharts Rv τ').chart (Sum.inl (Sum.inl i)) (Sum.inr ()) := by
  set e1 := (openAtlas S Rv.R.exterior Rv.R.exterior_nonempty).chart i
  set e2 := (openAtlas (fibY B τ he₁ he₂ hcharts) (secondLevelCharts τ Rv).exterior
      (secondLevelCharts τ Rv).exterior_nonempty).chart (Sum.inl i)
  have ht1 : ∀ᶠ z in 𝓝 w, z ∈ e1.target := e1.open_target.mem_nhds hw1
  have ht2 : ∀ᶠ z in 𝓝 w, z ∈ e2.target := e2.open_target.mem_nhds hw2
  have hb1' : ∀ᶠ z in 𝓝 w, e1.symm z ∈ (secondBranch Rv.R τ').source :=
    (e1.continuousAt_symm hw1).preimage_mem_nhds ((secondBranch Rv.R τ').open_source.mem_nhds hb1)
  have hb2' : ∀ᶠ z in 𝓝 w, e2.symm z ∈ (secondBranch (secondLevelCharts τ Rv) τ').source :=
    (e2.continuousAt_symm hw2).preimage_mem_nhds
      ((secondBranch (secondLevelCharts τ Rv) τ').open_source.mem_nhds hb2)
  filter_upwards [ht1, ht2, hb1', hb2'] with z hz1 hz2 hz3 hz4
  have hzB : z ∈ ((openAtlas S B.exterior B.exterior_nonempty).chart i).target :=
    openChart_target_subset (fibY B τ he₁ he₂ hcharts) _ _ _ hz2
  change (fib1 B hcharts Rv τ').chart (Sum.inr ()) (exteriorInclusion Rv.R τ' (e1.symm z)) =
    (fib2 B τ he₁ he₂ hcharts Rv τ').chart (Sum.inr ())
      (exteriorInclusion (secondLevelCharts τ Rv) τ' (e2.symm z))
  rw [pairFib_inr_second hcharts Rv.hr₁ Rv.hr₂ τ' _ hz3,
    pairFib_inr_second (fibY_charts B τ he₁ he₂ hcharts) rfl rfl τ' _ hz4,
    openChart_symm_val (fibY B τ he₁ he₂ hcharts) _ _ _ hz2]
  change τ'.value / Rv.R.second _ = τ'.value / (secondLevelCharts τ Rv).second (exteriorInclusion B τ
    (((openAtlas S B.exterior B.exterior_nonempty).chart i).symm z))
  rw [secondLevel_second_apply, openChart_symm_val S _ _ _ hz1, openChart_symm_val S _ _ _ hzB]

/-- The lift of `A` to the fibre. -/
abbrev liftA : ArcGeom (fibY B τ he₁ he₂ hcharts) (secondLevelCharts τ Rv) r hr hr1 :=
  liftArc B τ hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) Rv A hA

theorem fin_pt1 : ((openAtlas S Rv.R.exterior Rv.R.exterior_nonempty).chart
    (A.chain.index (Fin.last A.n))).symm (A.chain.curve (Fin.last A.n) 1) =
      firstCutPoint Rv.R r hr hr1 := A.finish_eq

include hA in
theorem fin_pt2 : ((openAtlas (fibY B τ he₁ he₂ hcharts) (secondLevelCharts τ Rv).exterior
    (secondLevelCharts τ Rv).exterior_nonempty).chart
    (Sum.inl (A.chain.index (Fin.last A.n)))).symm (A.chain.curve (Fin.last A.n) 1) =
      firstCutPoint (secondLevelCharts τ Rv) r hr hr1 :=
  (liftA B τ he₁ he₂ hcharts Rv A hA).finish_eq

theorem st_pt1 : ((openAtlas S Rv.R.exterior Rv.R.exterior_nonempty).chart
    (A.chain.index 0)).symm (A.chain.curve 0 0) = secondCutPoint Rv.R r hr hr1 := A.start_eq

include hA in
theorem st_pt2 : ((openAtlas (fibY B τ he₁ he₂ hcharts) (secondLevelCharts τ Rv).exterior
    (secondLevelCharts τ Rv).exterior_nonempty).chart
    (Sum.inl (A.chain.index 0))).symm (A.chain.curve 0 0) =
      secondCutPoint (secondLevelCharts τ Rv) r hr hr1 :=
  (liftA B τ he₁ he₂ hcharts Rv A hA).start_eq

include hA in
theorem mem2 (k : Fin (A.n + 1)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    A.chain.curve k t ∈ ((openAtlas (fibY B τ he₁ he₂ hcharts) (secondLevelCharts τ Rv).exterior
      (secondLevelCharts τ Rv).exterior_nonempty).chart (Sum.inl (A.chain.index k))).target :=
  (liftA B τ he₁ he₂ hcharts Rv A hA).chain.mem k (by simpa only [uIcc_of_le zero_le_one] using ht)

theorem mem1 (k : Fin (A.n + 1)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    A.chain.curve k t ∈ ((openAtlas S Rv.R.exterior Rv.R.exterior_nonempty).chart
      (A.chain.index k)).target :=
  A.chain.mem k (by simpa only [uIcc_of_le zero_le_one] using ht)

include hA in
/-- The transitions to the neck agree at the end of the arc. -/
theorem deriv_first_eq :
    deriv (transition (fib1 B hcharts Rv τ').chart (Sum.inl (A.chain.index (Fin.last A.n)))
        (Sum.inr ())) (A.chain.curve (Fin.last A.n) 1) =
      deriv (transition (fib2 B τ he₁ he₂ hcharts Rv τ').chart
        (Sum.inl (Sum.inl (A.chain.index (Fin.last A.n)))) (Sum.inr ()))
        (A.chain.curve (Fin.last A.n) 1) := by
  apply Filter.EventuallyEq.deriv_eq
  apply trans_first_eventuallyEq B τ he₁ he₂ hcharts Rv τ' _ (mem1 B Rv A _ (by simp))
    (mem2 B τ he₁ he₂ hcharts Rv A hA _ (by simp))
  · rw [fin_pt1 B Rv A]; exact firstCutPoint_branch _ _ _ _ _
  · rw [fin_pt2 B τ he₁ he₂ hcharts Rv A hA]; exact firstCutPoint_branch _ _ _ _ _

include hA in
/-- The transitions to the neck agree at the start of the arc. -/
theorem deriv_second_eq :
    deriv (transition (fib1 B hcharts Rv τ').chart (Sum.inl (A.chain.index 0)) (Sum.inr ()))
        (A.chain.curve 0 0) =
      deriv (transition (fib2 B τ he₁ he₂ hcharts Rv τ').chart
        (Sum.inl (Sum.inl (A.chain.index 0))) (Sum.inr ())) (A.chain.curve 0 0) := by
  apply Filter.EventuallyEq.deriv_eq
  apply trans_second_eventuallyEq B τ he₁ he₂ hcharts Rv τ' _ (mem1 B Rv A _ (by simp))
    (mem2 B τ he₁ he₂ hcharts Rv A hA _ (by simp))
  · rw [st_pt1 B Rv A]; exact secondCutPoint_branch _ _ _ _ _
  · rw [st_pt2 B τ he₁ he₂ hcharts Rv A hA]; exact secondCutPoint_branch _ _ _ _ _

end Transfer

/-! ### The seam transition is the inverse of the start transition -/

section Seam

variable {Z : Type} [TopologicalSpace Z] [T2Space Z] [ChartedSpace ℂ Z] [CompactSpace Z]
variable {S' : FiniteHolAtlas Z} {R : BaseCharts Z} {r₁ r₂ : S'.ι}
variable (hch : ∀ i, S'.chart i ∈ complexGroupoid.maximalAtlas Z)
variable (hr₁ : S'.chart r₁ = R.first) (hr₂ : S'.chart r₂ = R.second) (τ' : Parameter)
variable {r : ℝ} {hr : 1 / 4 < r} {hr1 : r < 1} (A₀ : ArcGeom S' R r hr hr1)

theorem seam_inverse :
    deriv (transition (pairFib hch hr₁ hr₂ τ').chart (Sum.inl (A₀.chain.index 0)) (Sum.inr ()))
        (A₀.chain.curve 0 0) *
      deriv (transition (pairFib hch hr₁ hr₂ τ').chart (Sum.inr ()) (Sum.inl (A₀.chain.index 0)))
        (neckCrossing τ' r 1) = 1 := by
  set F := pairFib hch hr₁ hr₂ τ'
  set i := A₀.chain.index 0
  set e := (openAtlas S' R.exterior R.exterior_nonempty).chart i
  have hr0 : 0 < r := by linarith
  have hc0 : A₀.chain.curve 0 0 ∈ e.target := A₀.chain.mem _ (by simp)
  have hx0 : e.symm (A₀.chain.curve 0 0) = secondCutPoint R r hr hr1 := A₀.start_eq
  have hz1m : neckCrossing τ' r 1 ∈ τ'.neck :=
    neckCrossing_mem τ' r hr0 hr1 (by linarith [τ'.small]) (by norm_num)
  have hsrc : neckCrossing τ' r 1 ∈ (transition F.chart (Sum.inr ()) (Sum.inl i)).source := by
    refine ⟨pairFib_inr_target hch hr₁ hr₂ τ' hz1m, ?_⟩
    change (F.chart (Sum.inr ())).symm (neckCrossing τ' r 1) ∈ (F.chart (Sum.inl i)).source
    rw [neck_crossing_chart_finish R τ' S' hch _ _ r hr hr1, ← hx0, ← pairFib_inl_symm]
    exact (F.chart (Sum.inl i)).map_target hc0
  have hval : transition F.chart (Sum.inr ()) (Sum.inl i) (neckCrossing τ' r 1) =
      A₀.chain.curve 0 0 := by
    change F.chart (Sum.inl i) ((F.chart (Sum.inr ())).symm (neckCrossing τ' r 1)) = _
    rw [neck_crossing_chart_finish R τ' S' hch _ _ r hr hr1, ← hx0, pairFib_inl_apply]
    exact e.right_inv hc0
  have hinv := transition_deriv_inverse F.chart F.holo (Sum.inr ()) (Sum.inl i) hsrc
  rw [hval] at hinv
  exact hinv

end Seam

section Transfer2

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
variable (B : BaseCharts X) (τ : Parameter) {S : FiniteHolAtlas X}
variable {e₁ e₂ : S.ι} (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
variable (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
variable (Rv : ReservedCharts B S) (τ' : Parameter)
variable {r : ℝ} {hr : 1 / 4 < r} {hr1 : r < 1} (A : ArcGeom S Rv.R r hr hr1)
  (hA : Disjoint A.image (pairSources B))

include hA in
/-- The seam transitions agree. -/
theorem deriv_seam_eq :
    deriv (transition (fib1 B hcharts Rv τ').chart (Sum.inr ()) (Sum.inl (A.chain.index 0)))
        (neckCrossing τ' r 1) =
      deriv (transition (fib2 B τ he₁ he₂ hcharts Rv τ').chart (Sum.inr ())
        (Sum.inl (Sum.inl (A.chain.index 0)))) (neckCrossing τ' r 1) := by
  have h1 := seam_inverse hcharts Rv.hr₁ Rv.hr₂ τ' A
  have h2 := seam_inverse (fibY_charts B τ he₁ he₂ hcharts) (r₁ := Sum.inl Rv.r₁)
    (r₂ := Sum.inl Rv.r₂) rfl rfl τ' (liftA B τ he₁ he₂ hcharts Rv A hA)
  change deriv (transition (fib2 B τ he₁ he₂ hcharts Rv τ').chart
        (Sum.inl (Sum.inl (A.chain.index 0))) (Sum.inr ())) (A.chain.curve 0 0) *
      deriv (transition (fib2 B τ he₁ he₂ hcharts Rv τ').chart (Sum.inr ())
        (Sum.inl (Sum.inl (A.chain.index 0)))) (neckCrossing τ' r 1) = 1 at h2
  rw [← deriv_second_eq B τ he₁ he₂ hcharts Rv τ' A hA] at h2
  rw [eq_inv_of_mul_eq_one_right h1, eq_inv_of_mul_eq_one_right h2]

end Transfer2

section Transfer3

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
variable (B : BaseCharts X) (τ : Parameter) {S : FiniteHolAtlas X} (Q : SpinAtlas S)
variable {e₁ e₂ : S.ι} (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
variable (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
variable (Rv : ReservedCharts B S) (τ' : Parameter)
variable {r : ℝ} {hr : 1 / 4 < r} {hr1 : r < 1} (A : ArcGeom S Rv.R r hr hr1)
  (hA : Disjoint A.image (pairSources B))

/-- The plumbed spin atlas of the fibre. -/
abbrev spinY : SpinAtlas (fibY B τ he₁ he₂ hcharts) :=
  plumbingSpinAtlas B τ S Q e₁ e₂ he₁ he₂ hcharts

/-- The plumbed spin atlas at the reserved pair. -/
abbrev spin1 : SpinAtlas (fib1 B hcharts Rv τ') :=
  plumbingSpinAtlas Rv.R τ' S Q Rv.r₁ Rv.r₂ Rv.hr₁ Rv.hr₂ hcharts

/-- The plumbed spin atlas at the lifted reserved pair (second level). -/
abbrev spin2 : SpinAtlas (fib2 B τ he₁ he₂ hcharts Rv τ') :=
  plumbingSpinAtlas (secondLevelCharts τ Rv) τ' (fibY B τ he₁ he₂ hcharts)
    (spinY B τ Q he₁ he₂ hcharts) (Sum.inl Rv.r₁) (Sum.inl Rv.r₂) rfl rfl
    (fibY_charts B τ he₁ he₂ hcharts)

include hA in
theorem coeff_join_eq (j : Fin A.n) :
    (spinCocycle (spin1 B Q hcharts Rv τ')).coeff (Sum.inl (A.chain.index j.castSucc))
        (Sum.inl (A.chain.index j.succ)) (A.chain.curve j.castSucc 1) =
      (spinCocycle (spin2 B τ Q he₁ he₂ hcharts Rv τ')).coeff
        (Sum.inl (Sum.inl (A.chain.index j.castSucc))) (Sum.inl (Sum.inl (A.chain.index j.succ)))
        (A.chain.curve j.castSucc 1) := by
  have hz1 := chain_join_mem A.chain j
  have hz2 : A.chain.curve j.castSucc 1 ∈ (transition (openAtlas (fibY B τ he₁ he₂ hcharts)
      (secondLevelCharts τ Rv).exterior (secondLevelCharts τ Rv).exterior_nonempty).chart
      (Sum.inl (A.chain.index j.castSucc)) (Sum.inl (A.chain.index j.succ))).source :=
    chain_join_mem (liftA B τ he₁ he₂ hcharts Rv A hA).chain j
  have hz3 : A.chain.curve j.castSucc 1 ∈ (transition (openAtlas S B.exterior
      B.exterior_nonempty).chart (A.chain.index j.castSucc) (A.chain.index j.succ)).source :=
    chain_join_mem (arcExtChain B Rv A hA) j
  rw [plumbingSpinCocycle_coeff_exterior Rv.R τ' S Q Rv.r₁ Rv.r₂ Rv.hr₁ Rv.hr₂ hcharts _ _ hz1,
    plumbingSpinCocycle_coeff_exterior (secondLevelCharts τ Rv) τ' (fibY B τ he₁ he₂ hcharts)
      (spinY B τ Q he₁ he₂ hcharts) (Sum.inl Rv.r₁) (Sum.inl Rv.r₂) rfl rfl
      (fibY_charts B τ he₁ he₂ hcharts) _ _ hz2,
    plumbingSpinCocycle_coeff_exterior B τ S Q e₁ e₂ he₁ he₂ hcharts _ _ hz3]

include hA in
theorem coeff_last_eq :
    (spinCocycle (spin1 B Q hcharts Rv τ')).coeff (Sum.inl (A.chain.index (Fin.last A.n)))
        (Sum.inr ()) (A.chain.curve (Fin.last A.n) 1) =
      (spinCocycle (spin2 B τ Q he₁ he₂ hcharts Rv τ')).coeff
        (Sum.inl (Sum.inl (A.chain.index (Fin.last A.n)))) (Sum.inr ())
        (A.chain.curve (Fin.last A.n) 1) := by
  have hr0 : 0 < r := by linarith
  rw [coeff_inl_inr_first hcharts Rv.hr₁ Rv.hr₂ Q τ' _ (mem1 B Rv A _ (by simp))
      (by rw [fin_pt1 B Rv A]; exact firstCutPoint_branch _ _ _ _ _),
    coeff_inl_inr_first (fibY_charts B τ he₁ he₂ hcharts) (r₁ := Sum.inl Rv.r₁)
      (r₂ := Sum.inl Rv.r₂) rfl rfl (spinY B τ Q he₁ he₂ hcharts) τ' _
      (mem2 B τ he₁ he₂ hcharts Rv A hA _ (by simp))
      (by rw [fin_pt2 B τ he₁ he₂ hcharts Rv A hA]; exact firstCutPoint_branch _ _ _ _ _)]
  congr 1
  rw [fin_pt1 B Rv A, fin_pt2 B τ he₁ he₂ hcharts Rv A hA]
  have hrt := cut_mem_target Rv.R.first Rv.R.first_disk hr0 hr1
  change Q.change (A.chain.index (Fin.last A.n)) Rv.r₁ (Rv.R.first.symm r) =
    plumbingSpinChange B τ S Q e₁ e₂ he₁ he₂ (Sum.inl (A.chain.index (Fin.last A.n)))
      (Sum.inl Rv.r₁) ((secondLevelCharts τ Rv).first.symm r)
  rw [secondLevel_first_symm B τ Rv hrt, plumbingSpinChange_exterior]
  refine ⟨?_, by rw [Rv.hr₁]; exact Rv.R.first.map_target hrt⟩
  change Rv.R.first.symm r ∈ _
  have e := congrArg Subtype.val (fin_pt1 B Rv A)
  rw [openChart_symm_val S _ _ _ (mem1 B Rv A _ (by simp))] at e
  change _ = Rv.R.first.symm r at e
  rw [← e]
  exact (S.chart _).map_target (openChart_target_subset S _ _ _ (mem1 B Rv A _ (by simp)))

include hA in
theorem coeff_seam_eq :
    (spinCocycle (spin1 B Q hcharts Rv τ')).coeff (Sum.inr ()) (Sum.inl (A.chain.index 0))
        (neckCrossing τ' r 1) =
      (spinCocycle (spin2 B τ Q he₁ he₂ hcharts Rv τ')).coeff (Sum.inr ())
        (Sum.inl (Sum.inl (A.chain.index 0))) (neckCrossing τ' r 1) := by
  have hr0 : 0 < r := by linarith
  have hz1m : neckCrossing τ' r 1 ∈ τ'.neck :=
    neckCrossing_mem τ' r hr0 hr1 (by linarith [τ'.small]) (by norm_num)
  have hrt := cut_mem_target Rv.R.second Rv.R.second_disk hr0 hr1
  have e := congrArg Subtype.val (st_pt1 B Rv A)
  rw [openChart_symm_val S _ _ _ (mem1 B Rv A _ (by simp))] at e
  have e2 := congrArg Subtype.val (st_pt2 B τ he₁ he₂ hcharts Rv A hA)
  rw [openChart_symm_val (fibY B τ he₁ he₂ hcharts) _ _ _
    (mem2 B τ he₁ he₂ hcharts Rv A hA _ (by simp))] at e2
  have hxi1 : ((secondCutPoint Rv.R r hr hr1 : Rv.R.exterior) : X) ∈
      (S.chart (A.chain.index 0)).source := by
    rw [← e]
    exact (S.chart _).map_target (openChart_target_subset S _ _ _ (mem1 B Rv A _ (by simp)))
  have hxi2 : ((secondCutPoint (secondLevelCharts τ Rv) r hr hr1 : _) : Fiber B τ) ∈
      ((fibY B τ he₁ he₂ hcharts).chart (Sum.inl (A.chain.index 0))).source := by
    rw [← e2]
    exact (_ : OpenPartialHomeomorph _ ℂ).map_target (openChart_target_subset
      (fibY B τ he₁ he₂ hcharts) _ _ _ (mem2 B τ he₁ he₂ hcharts Rv A hA _ (by simp)))
  rw [coeff_inr_inl_second hcharts Rv.hr₁ Rv.hr₂ Q τ' _ hz1m _
      (neck_crossing_chart_finish Rv.R τ' S hcharts _ _ r hr hr1)
      (secondCutPoint_branch _ _ _ _ _) hxi1,
    coeff_inr_inl_second (fibY_charts B τ he₁ he₂ hcharts) (r₁ := Sum.inl Rv.r₁)
      (r₂ := Sum.inl Rv.r₂) rfl rfl (spinY B τ Q he₁ he₂ hcharts) τ' _ hz1m _
      (neck_crossing_chart_finish (secondLevelCharts τ Rv) τ' (fibY B τ he₁ he₂ hcharts)
        (fibY_charts B τ he₁ he₂ hcharts) _ _ r hr hr1)
      (secondCutPoint_branch _ _ _ _ _) hxi2]
  change Rv.R.second (Rv.R.second.symm r) / neckSpinRoot τ' *
      Q.change (A.chain.index 0) Rv.r₂ (Rv.R.second.symm r) =
    (secondLevelCharts τ Rv).second ((secondLevelCharts τ Rv).second.symm r) /
      neckSpinRoot τ' * plumbingSpinChange B τ S Q e₁ e₂ he₁ he₂ (Sum.inl (A.chain.index 0))
      (Sum.inl Rv.r₂) ((secondLevelCharts τ Rv).second.symm r)
  rw [secondLevel_second_symm B τ Rv hrt, secondLevel_second_apply, plumbingSpinChange_exterior]
  exact ⟨hxi1, by rw [Rv.hr₂]; exact Rv.R.second.map_target hrt⟩

include hA in
/-- **Transfer of a second-level neck closure** of the lift of `A` to a first-level neck closure
of `A` with the same spin value. -/
theorem spin_transfer_core [PreconnectedSpace X] {s : ℝ} (hs : τ'.value = s) (hs0 : 0 < s)
    (φ : ℝ → ℝ) (h0 : φ 0 = 0) (h1 : φ 1 = 1) (hφ : ContDiff ℝ 1 φ)
    (hmono : StrictMonoOn φ (Icc 0 1))
    (bNew' : ArithCoh.Theta.EmbeddedLoop (fib2 B τ he₁ he₂ hcharts Rv τ'))
    (h' : bNew'.len = A.n + 1)
    (hseg : ∀ k : Fin (A.n + 1),
      bNew'.chain.index (Fin.cast (congrArg (· + 1) h'.symm) k.castSucc) =
          Sum.inl (Sum.inl (A.chain.index k)) ∧
        bNew'.chain.curve (Fin.cast (congrArg (· + 1) h'.symm) k.castSucc) = A.chain.curve k)
    (hlast : bNew'.chain.index (Fin.cast (congrArg (· + 1) h'.symm) (Fin.last (A.n + 1))) =
      Sum.inr ())
    (hcurve : bNew'.chain.curve (Fin.cast (congrArg (· + 1) h'.symm) (Fin.last (A.n + 1))) =
      fun t => neckCrossing τ' r (φ t)) :
    ∃ bNew : ArithCoh.Theta.EmbeddedLoop (fib1 B hcharts Rv τ'),
      Closes hcharts Rv.hr₁ Rv.hr₂ A τ' bNew ∧
      ArithCoh.Theta.spinQuadratic _ (spinCocycle (spin1 B Q hcharts Rv τ'))
          (spinData_spinCocycle (spin1 B Q hcharts Rv τ')) bNew.toImmersedLoop =
        ArithCoh.Theta.spinQuadratic _ (spinCocycle (spin2 B τ Q he₁ he₂ hcharts Rv τ'))
          (spinData_spinCocycle (spin2 B τ Q he₁ he₂ hcharts Rv τ')) bNew'.toImmersedLoop := by
  obtain ⟨⟨⟨len, D, hcl⟩, hreg, hvj, hvs⟩, hinj⟩ := bNew'
  change len = A.n + 1 at h'
  subst h'
  simp only [Fin.cast_eq_self] at hseg hlast hcurve
  change ∀ k : Fin (A.n + 1), D.index k.castSucc = _ ∧ D.curve k.castSucc = _ at hseg
  change D.index (Fin.last (A.n + 1)) = _ at hlast
  change D.curve (Fin.last (A.n + 1)) = _ at hcurve
  have hreg1 : ∀ t ∈ uIcc (0 : ℝ) 1, deriv (phiNeck (r := r) τ' φ) t ≠ 0 := by
    intro t ht
    have := hreg (Fin.last _) t ht
    rw [hcurve] at this
    exact this
  have hjoin1 : deriv (transition (fib1 B hcharts Rv τ').chart
      (Sum.inl (A.chain.index (Fin.last A.n))) (Sum.inr ())) (A.chain.curve (Fin.last A.n) 1) *
      deriv (A.chain.curve (Fin.last A.n)) 1 = deriv (phiNeck (r := r) τ' φ) 0 := by
    have := hvj (Fin.last A.n)
    rw [Fin.succ_last, (hseg _).1, (hseg _).2, hlast, hcurve] at this
    rw [deriv_first_eq B τ he₁ he₂ hcharts Rv τ' A hA]
    exact this
  have hseam1 : deriv (transition (fib1 B hcharts Rv τ').chart (Sum.inr ())
      (Sum.inl (A.chain.index 0))) (phiNeck (r := r) τ' φ 1) * deriv (phiNeck (r := r) τ' φ) 1 =
      deriv (A.chain.curve 0) 0 := by
    have := hvs
    have e0 : (0 : Fin (A.n + 1 + 1)) = (0 : Fin (A.n + 1)).castSucc := rfl
    rw [e0, (hseg _).1, (hseg _).2, hlast, hcurve] at this
    have e1 : phiNeck (r := r) τ' φ 1 = neckCrossing τ' r 1 := by rw [phiNeck, h1]
    rw [e1, deriv_seam_eq B τ he₁ he₂ hcharts Rv τ' A hA]
    beta_reduce at this
    rw [h1] at this
    exact this
  refine ⟨phiLoop hcharts Rv.hr₁ Rv.hr₂ A τ' hs hs0 φ h0 h1 hφ hmono hreg1 hjoin1 hseam1,
    phiLoop_closes hcharts Rv.hr₁ Rv.hr₂ A τ' hs hs0 φ h0 h1 hφ hmono hreg1 hjoin1 hseam1, ?_⟩
  rw [spinQuadratic_spinCocycle_eq_one, spinQuadratic_spinCocycle_eq_one]
  classical
  unfold ArithCoh.Theta.spinQuadraticOf
  refine if_congr ?_ rfl rfl
  set C := phiChain hcharts Rv.hr₁ Rv.hr₂ A τ' φ h0 h1 hφ hmono
  have hcur : ∀ k, C.curve k = D.curve k := by
    intro k
    induction k using Fin.lastCases with
    | last => rw [phiChain_curve_last, hcurve]; rfl
    | cast j => rw [phiChain_curve_cs, (hseg j).2]
  have hcj : ∀ k : Fin (A.n + 1),
      (spinCocycle (spin1 B Q hcharts Rv τ')).coeff (C.index k.castSucc) (C.index k.succ)
        (C.curve k.castSucc 1) =
      (spinCocycle (spin2 B τ Q he₁ he₂ hcharts Rv τ')).coeff (D.index k.castSucc)
        (D.index k.succ) (D.curve k.castSucc 1) := by
    intro k
    induction k using Fin.lastCases with
    | last =>
      rw [Fin.succ_last, phiChain_index_cs, phiChain_index_last, phiChain_curve_cs, (hseg _).1,
        (hseg _).2, hlast]
      exact coeff_last_eq B τ Q he₁ he₂ hcharts Rv τ' A hA
    | cast j =>
      rw [Fin.succ_castSucc, phiChain_index_cs, phiChain_index_cs, phiChain_curve_cs, (hseg _).1,
        (hseg _).1, (hseg _).2]
      exact coeff_join_eq B τ Q he₁ he₂ hcharts Rv τ' A hA j
  have hcs : (spinCocycle (spin1 B Q hcharts Rv τ')).coeff (C.index (Fin.last (A.n + 1)))
        (C.index 0) (C.curve (Fin.last (A.n + 1)) 1) =
      (spinCocycle (spin2 B τ Q he₁ he₂ hcharts Rv τ')).coeff (D.index (Fin.last (A.n + 1)))
        (D.index 0) (D.curve (Fin.last (A.n + 1)) 1) := by
    have e0 : (0 : Fin (A.n + 1 + 1)) = (0 : Fin (A.n + 1)).castSucc := rfl
    rw [e0, phiChain_index_last, phiChain_index_cs, phiChain_curve_last, hlast, (hseg _).1,
      hcurve]
    change (spinCocycle (spin1 B Q hcharts Rv τ')).coeff _ _ (neckCrossing τ' r (φ 1)) =
      (spinCocycle (spin2 B τ Q he₁ he₂ hcharts Rv τ')).coeff _ _ (neckCrossing τ' r (φ 1))
    rw [h1]
    exact coeff_seam_eq B τ Q he₁ he₂ hcharts Rv τ' A hA
  constructor
  · rintro ⟨u, hu, hpos, hj, hsm⟩
    refine ⟨u, hu, fun k t ht => ?_, fun k => ?_, ?_⟩
    · have := hpos k t ht
      change 0 < 1 * u k t ^ 2 * deriv (C.curve k) t at this
      rw [hcur k] at this
      exact this
    · have := hj k
      change u k.castSucc 1 = (spinCocycle (spin1 B Q hcharts Rv τ')).coeff (C.index k.castSucc)
        (C.index k.succ) (C.curve k.castSucc 1) * u k.succ 0 at this
      rw [hcj k] at this
      exact this
    · change u (Fin.last (A.n + 1)) 1 = (spinCocycle (spin1 B Q hcharts Rv τ')).coeff
        (C.index (Fin.last (A.n + 1))) (C.index 0) (C.curve (Fin.last (A.n + 1)) 1) * u 0 0 at hsm
      rw [hcs] at hsm
      exact hsm
  · rintro ⟨u, hu, hpos, hj, hsm⟩
    refine ⟨u, hu, fun k t ht => ?_, fun k => ?_, ?_⟩
    · change 0 < 1 * u k t ^ 2 * deriv (C.curve k) t
      rw [hcur k]
      exact hpos k t ht
    · change u k.castSucc 1 = (spinCocycle (spin1 B Q hcharts Rv τ')).coeff (C.index k.castSucc)
        (C.index k.succ) (C.curve k.castSucc 1) * u k.succ 0
      rw [hcj k]
      exact hj k
    · change u (Fin.last (A.n + 1)) 1 = (spinCocycle (spin1 B Q hcharts Rv τ')).coeff
        (C.index (Fin.last (A.n + 1))) (C.index 0) (C.curve (Fin.last (A.n + 1)) 1) * u 0 0
      rw [hcs]
      exact hsm

include hA in
/-- **Spin evenness lifts** from a reserved arc to every lift of it on the fibre. -/
theorem arcSpinEven_lift [PreconnectedSpace X] {r' : ℝ} {hr' : 1 / 4 < r'} {hr1' : r' < 1}
    (A' : ArcGeom (fibY B τ he₁ he₂ hcharts) (secondLevelCharts τ Rv) r' hr' hr1')
    (hlift : ∃ h : A'.n = A.n, ∀ j : Fin (A.n + 1),
      A'.chain.index (Fin.cast (congrArg (· + 1) h.symm) j) = Sum.inl (A.chain.index j) ∧
        A'.chain.curve (Fin.cast (congrArg (· + 1) h.symm) j) = A.chain.curve j)
    (hAs : ArcSpinEven hcharts Rv.hr₁ Rv.hr₂ Q A) :
    ArcSpinEven (fibY_charts B τ he₁ he₂ hcharts) (r₁ := Sum.inl Rv.r₁) (r₂ := Sum.inl Rv.r₂)
      rfl rfl (spinY B τ Q he₁ he₂ hcharts) A' := by
  obtain ⟨hn, hj⟩ := hlift
  obtain ⟨n', ch', hst', hfi', hreg', hvj', hinj', hfne', hsd', hfd', hav1', hav2'⟩ := A'
  change n' = A.n at hn
  subst hn
  simp only [Fin.cast_eq_self] at hj
  change ∀ j, ch'.index j = _ ∧ ch'.curve j = _ at hj
  -- the radii agree
  have hrr : r' = r := by
    have hr0 : 0 < r := by linarith
    have hr0' : 0 < r' := by linarith
    have hm : ch'.curve 0 0 ∈ ((openAtlas (fibY B τ he₁ he₂ hcharts)
        (secondLevelCharts τ Rv).exterior (secondLevelCharts τ Rv).exterior_nonempty).chart
        (ch'.index 0)).target := ch'.mem 0 (by simp)
    have e := congrArg Subtype.val hst'
    change ((((openAtlas (fibY B τ he₁ he₂ hcharts) (secondLevelCharts τ Rv).exterior
      (secondLevelCharts τ Rv).exterior_nonempty).chart (ch'.index 0)).symm (ch'.curve 0 0) : _) :
        Fiber B τ) = (secondLevelCharts τ Rv).second.symm r' at e
    rw [openChart_symm_val (fibY B τ he₁ he₂ hcharts) _ _ _ hm] at e
    have hm' : ch'.curve 0 0 ∈ ((fibY B τ he₁ he₂ hcharts).chart (ch'.index 0)).target :=
      openChart_target_subset (fibY B τ he₁ he₂ hcharts) _ _ _ hm
    rw [(hj 0).1, (hj 0).2] at e hm'
    have hrt' := cut_mem_target Rv.R.second Rv.R.second_disk hr0' hr1'
    change exteriorInclusion B τ (((openAtlas S B.exterior B.exterior_nonempty).chart
      (A.chain.index 0)).symm (A.chain.curve 0 0)) = _ at e
    rw [secondLevel_second_symm B τ Rv hrt'] at e
    have e2 := congrArg Subtype.val ((exterior_openEmbedding B τ).injective e)
    change (((openAtlas S B.exterior B.exterior_nonempty).chart
      (A.chain.index 0)).symm (A.chain.curve 0 0) : X) = Rv.R.second.symm r' at e2
    rw [openChart_symm_val S _ _ _ hm'] at e2
    have e3 := congrArg Subtype.val (st_pt1 B Rv A)
    rw [openChart_symm_val S _ _ _ (mem1 B Rv A _ (by simp))] at e3
    change _ = Rv.R.second.symm r at e3
    have e4 : Rv.R.second.symm r' = Rv.R.second.symm r := e2.symm.trans e3
    have e5 := congrArg Rv.R.second e4
    rw [Rv.R.second.right_inv hrt', Rv.R.second.right_inv
      (cut_mem_target Rv.R.second Rv.R.second_disk hr0 hr1)] at e5
    exact_mod_cast e5
  subst hrr
  unfold ArcSpinEven
  filter_upwards [hAs] with k hk
  intro τ'' hτ bNew' hb'
  obtain ⟨h', hseg', hlast', φ, h0, h1, hφ, hmono, hcurve'⟩ := hb'
  set s : ℝ := 1 / ((k : ℝ) + 1) with hsdef
  have hs : τ''.value = s := by
    rw [hτ, parameterValue, hsdef]; push_cast; ring
  have hs0 : 0 < s := by positivity
  obtain ⟨bNew, hcl, hsp⟩ := spin_transfer_core B τ Q he₁ he₂ hcharts Rv τ'' A hA hs hs0 φ h0 h1
    hφ hmono bNew' h' (fun j => ⟨(hseg' j).1.trans (by rw [(hj j).1]), (hseg' j).2.trans (hj j).2⟩)
    hlast' hcurve'
  rw [← hsp]
  exact hk τ'' hτ bNew hcl

end Transfer3

/-! ### The residual `StepArcSpin` -/

/-- **Residual `StepArcSpin`, proved**: every lifted arc is spin even for the plumbed spin
structure of the next level, since the reserved arc it lifts is (`arcR_spin`). -/
theorem stepArcSpin : StepArcSpin := by
  intro g d L T m I _ _ _ _ LP
  refine ⟨?_, fun j => ?_⟩
  · exact arcSpinEven_lift L.B (stepParam L T.toTowerFay m) L.Q L.he₁ L.he₂ L.hcharts (L.res 0)
      (T.arcs.arcR 0).toArcGeom (T.arcs.arcR_avoidB 0) (LP 0).arc.toArcGeom (LP 0).arc_lift
      (T.arcs.arcR_spin 0)
  · exact arcSpinEven_lift L.B (stepParam L T.toTowerFay m) L.Q L.he₁ L.he₂ L.hcharts
      (L.res j.succ) (T.arcs.arcR j.succ).toArcGeom (T.arcs.arcR_avoidB j.succ)
      (LP j.succ).arc.toArcGeom (LP j.succ).arc_lift (T.arcs.arcR_spin j.succ)

/-- **`StepArcProps`, proved** (avoidance/disjointness from `nextArcProps_geom`, spin from
`stepArcSpin`). -/
theorem stepArcProps : StepArcProps := stepArcProps_of_spin stepArcSpin

/-- **The step residuals reduce to the two analytic ones**: all geometric residuals
(`NeckClosing`, `ClosurePeriods`, `StepRestrict`, `StepArcProps`) are proved. -/
theorem stepResiduals_of_analytic (hA : LevelAnalytic2) (hB : LiftBilinearMarked) :
    StepResiduals :=
  ⟨neckClosing, closurePeriods, hA, stepRestrict, hB, stepArcProps⟩

/-- **`StepResiduals ↔ LevelAnalytic2 ∧ LiftBilinearMarked`.** -/
theorem stepResiduals_iff_analytic : StepResiduals ↔ LevelAnalytic2 ∧ LiftBilinearMarked :=
  ⟨fun h => ⟨h.analytic, h.bilinear⟩, fun h => stepResiduals_of_analytic h.1 h.2⟩

end ArithCoh.Jorgenson.Degeneration.TowerFay2
