module

public import RequestProject.Jorgenson.Degeneration.TowerFay2GeomPeriods

/-!
# Neck closures of embedded arcs (`NeckClosing`)

For an arc `A : ArcGeom S R r hr hr1` and a real positive parameter `τ = s` with
`β₀ + β₁ ≤ 3` (`β₀ = −v_F / (r L)`, `β₁ = −v_S / (r L)`, `L = log s − 2 log r`, `v_S, v_F` the
radial speeds of `A` at its two ends, `ArcGeom.start_dir`, `ArcGeom.finish_dir`), the closure

`closureChain A τ = (pushed A) · neckCrossing τ r ∘ herm β₀ β₁`

is an embedded C¹ loop of the plumbing fibre (`closureLoop`), and `Closes A τ (closureLoop …)`.
-/

@[expose] public noncomputable section

open Set Topology Filter

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.TowerFay2

open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
  ArithCoh.Jorgenson.Degeneration.Differentials ArithCoh.Jorgenson.Degeneration.Plumbing
  ArithCoh.Jorgenson.Degeneration.SpinGeometry ArithCoh.Jorgenson.Degeneration.Fay
  ArithCoh.Jorgenson.ThetaBridge ArithCoh.Jorgenson.Degeneration.FibreMarking
  ArithCoh.Jorgenson.Degeneration.PairTower ArithCoh.Jorgenson.Degeneration.MarkingLift
  ArithCoh.Jorgenson.Degeneration.PairZero

attribute [local instance] fiberChartedSpace

section Fibre

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] [CompactSpace X]
variable {S : FiniteHolAtlas X} {R : BaseCharts X} {r₁ r₂ : S.ι}
variable (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
variable (hr₁ : S.chart r₁ = R.first) (hr₂ : S.chart r₂ = R.second) (τ : Parameter)

theorem pairFib_inl_symm (i : S.ι) (w : ℂ) :
    ((pairFib hcharts hr₁ hr₂ τ).chart (Sum.inl i)).symm w =
      exteriorInclusion R τ (((openAtlas S R.exterior R.exterior_nonempty).chart i).symm w) := rfl

theorem pairFib_inl_apply (i : S.ι) (x : R.exterior) :
    (pairFib hcharts hr₁ hr₂ τ).chart (Sum.inl i) (exteriorInclusion R τ x) =
      (openAtlas S R.exterior R.exterior_nonempty).chart i x := by
  simp only [plumbingDifferentialAtlas, gluedAtlas, liftedChart]
  rw [OpenPartialHomeomorph.lift_openEmbedding_apply]

theorem pairFib_inr_apply (z : τ.neck) :
    (pairFib hcharts hr₁ hr₂ τ).chart (Sum.inr ()) (neckInclusion R τ z) = z := by
  simp only [plumbingDifferentialAtlas, gluedAtlas, liftedChart]
  rw [OpenPartialHomeomorph.lift_openEmbedding_apply]
  rfl

theorem pairFib_inr_symm {z : ℂ} (hz : z ∈ τ.neck) :
    ((pairFib hcharts hr₁ hr₂ τ).chart (Sum.inr ())).symm z = neckInclusion R τ ⟨z, hz⟩ :=
  neck_differential_chart_symm R τ S hcharts _ _ hz

theorem pairFib_inr_target {z : ℂ} (hz : z ∈ τ.neck) :
    z ∈ ((pairFib hcharts hr₁ hr₂ τ).chart (Sum.inr ())).target := by
  simp only [plumbingDifferentialAtlas, gluedAtlas, liftedChart]
  rw [OpenPartialHomeomorph.lift_openEmbedding_target]
  change z ∈ (τ.neck.openPartialHomeomorphSubtypeCoe τ.neck_nonempty).target
  rw [TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target]
  exact hz

theorem pairFib_neck_mem_source (z : τ.neck) :
    neckInclusion R τ z ∈ ((pairFib hcharts hr₁ hr₂ τ).chart (Sum.inr ())).source := by
  rw [← pairFib_inr_symm hcharts hr₁ hr₂ τ z.2]
  exact ((pairFib hcharts hr₁ hr₂ τ).chart (Sum.inr ())).map_target
    (pairFib_inr_target hcharts hr₁ hr₂ τ z.2)

theorem pairFib_transition_inl (i j : S.ι) :
    transition (pairFib hcharts hr₁ hr₂ τ).chart (Sum.inl i) (Sum.inl j) =
      transition (openAtlas S R.exterior R.exterior_nonempty).chart i j := by
  simp only [plumbingDifferentialAtlas, gluedAtlas, transition, liftedChart,
    OpenPartialHomeomorph.lift_openEmbedding_trans]

/-- The neck coordinate of a point of the first branch. -/
theorem pairFib_inr_first (x : R.exterior) (hx : x ∈ (firstBranch R τ).source) :
    (pairFib hcharts hr₁ hr₂ τ).chart (Sum.inr ()) (exteriorInclusion R τ x) = R.first x := by
  rw [glue_first R τ x hx, pairFib_inr_apply, firstBranch_apply _ _ _ hx]

/-- The neck coordinate of a point of the second branch. -/
theorem pairFib_inr_second (x : R.exterior) (hx : x ∈ (secondBranch R τ).source) :
    (pairFib hcharts hr₁ hr₂ τ).chart (Sum.inr ()) (exteriorInclusion R τ x) =
      τ.value / R.second x := by
  rw [glue_second R τ x hx, pairFib_inr_apply, secondBranch_apply _ _ _ hx]

end Fibre


/-! ### The closure chain -/

section Closure

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] [CompactSpace X]
variable {S : FiniteHolAtlas X} {R : BaseCharts X} {r₁ r₂ : S.ι}
variable (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
variable (hr₁ : S.chart r₁ = R.first) (hr₂ : S.chart r₂ = R.second)
variable {r : ℝ} {hr : 1 / 4 < r} {hr1 : r < 1} (A : ArcGeom S R r hr hr1)

/-- The radial speed of the arc at its start (second cut point). -/
def ArcGeom.vS : ℝ := A.start_dir.choose

/-- The radial speed of the arc at its end (first cut point). -/
def ArcGeom.vF : ℝ := A.finish_dir.choose

theorem ArcGeom.vS_pos : 0 < A.vS := A.start_dir.choose_spec.1
theorem ArcGeom.vF_pos : 0 < A.vF := A.finish_dir.choose_spec.1

theorem ArcGeom.vS_spec : HasDerivWithinAt
    (fun t => R.second ((((openAtlas S R.exterior R.exterior_nonempty).chart (A.chain.index 0)).symm
      (A.chain.curve 0 t) : R.exterior) : X)) (A.vS : ℂ) (Ici 0) 0 :=
  A.start_dir.choose_spec.2

theorem ArcGeom.vF_spec : HasDerivWithinAt
    (fun t => R.first ((((openAtlas S R.exterior R.exterior_nonempty).chart
      (A.chain.index (Fin.last A.n))).symm (A.chain.curve (Fin.last A.n) t) : R.exterior) : X))
      (-(A.vF : ℂ)) (Iic 1) 1 :=
  A.finish_dir.choose_spec.2

/-- The Hermite slope at the start of the neck segment. -/
def cβ₀ (s : ℝ) : ℝ := -A.vF / (r * nL s r)

/-- The Hermite slope at the end of the neck segment. -/
def cβ₁ (s : ℝ) : ℝ := -A.vS / (r * nL s r)

variable (τ : Parameter) {s : ℝ} (hs : τ.value = s) (hs0 : 0 < s)

include A hs hs0 in
theorem closure_nL_neg : nL s r < 0 := nL_neg hs0 (s_lt_r_sq τ hs r hr)

include hs hs0 in
theorem cβ₀_pos : 0 < cβ₀ A s := by
  have hr0 : 0 < r := by linarith
  unfold cβ₀
  exact div_pos_of_neg_of_neg (by linarith [A.vF_pos])
    (mul_neg_of_pos_of_neg hr0 (closure_nL_neg A τ hs hs0))

include hs hs0 in
theorem cβ₁_pos : 0 < cβ₁ A s := by
  have hr0 : 0 < r := by linarith
  unfold cβ₁
  exact div_pos_of_neg_of_neg (by linarith [A.vS_pos])
    (mul_neg_of_pos_of_neg hr0 (closure_nL_neg A τ hs hs0))

/-- **The neck segment of the closure**, `neckCrossing τ r ∘ herm β₀ β₁`. -/
def closureNeck (s : ℝ) (t : ℝ) : ℂ := neckCrossing τ r (herm (cβ₀ A s) (cβ₁ A s) t)

variable (hb : cβ₀ A s + cβ₁ A s ≤ 3)

theorem closureNeck_contDiff : ContDiff ℝ 1 (closureNeck A τ s) :=
  (neckCrossing_smooth τ r).comp (herm_contDiff _ _)

include hs hs0 hb in
theorem closureNeck_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : closureNeck A τ s t ∈ τ.neck :=
  neckCrossing_mem τ r (by linarith) hr1 (by linarith [τ.small])
    (herm_mem (cβ₀_pos A τ hs hs0) (cβ₁_pos A τ hs hs0) hb ht)

theorem closureNeck_hasDerivAt (t : ℝ) :
    HasDerivAt (closureNeck A τ s)
      ((herm' (cβ₀ A s) (cβ₁ A s) t : ℂ) *
        (neckCrossing τ r (herm (cβ₀ A s) (cβ₁ A s) t) * crossingLog τ r)) t := by
  have h := (neckCrossing_hasDerivAt τ r (herm (cβ₀ A s) (cβ₁ A s) t)).scomp t
    (herm_hasDerivAt (cβ₀ A s) (cβ₁ A s) t)
  rw [Complex.real_smul] at h
  exact h

theorem closureNeck_zero : closureNeck A τ s 0 = neckCrossing τ r 0 := by simp [closureNeck]
theorem closureNeck_one : closureNeck A τ s 1 = neckCrossing τ r 1 := by simp [closureNeck]

/-- **The closure chain**: the pushed arc followed by the neck segment. -/
def closureChain : ChartChain (pairFib hcharts hr₁ hr₂ τ) (A.n + 1) :=
  (exteriorChartChain τ hcharts (hr₁ ▸ hcharts r₁) (hr₂ ▸ hcharts r₂) A.chain).appendSegment
    (Sum.inr ()) (closureNeck A τ s) (closureNeck_contDiff A τ) (by
      intro t ht
      change closureNeck A τ s t ∈
        (τ.neck.openPartialHomeomorphSubtypeCoe τ.neck_nonempty).target
      rw [TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target]
      exact closureNeck_mem A τ hs hs0 hb (by simpa only [uIcc_of_le zero_le_one] using ht))
    (by
      rw [exteriorChartChain_finish, closureNeck_zero, A.finish_eq]
      exact (neck_crossing_chart_start R τ S hcharts _ _ r hr hr1).symm)

theorem closureChain_closed :
    (closureChain hcharts hr₁ hr₂ A τ hs hs0 hb).finish =
      (closureChain hcharts hr₁ hr₂ A τ hs hs0 hb).start := by
  rw [closureChain, ChartChain.appendSegment_finish, ChartChain.appendSegment_start,
    exteriorChartChain_start, closureNeck_one,
    neck_crossing_chart_finish R τ S hcharts _ _ r hr hr1, A.start_eq]

theorem closureChain_index_cs (j : Fin (A.n + 1)) :
    (closureChain hcharts hr₁ hr₂ A τ hs hs0 hb).index j.castSucc = Sum.inl (A.chain.index j) := by
  change Fin.lastCases (motive := fun _ => (pairFib hcharts hr₁ hr₂ τ).ι) (Sum.inr ())
    (fun k => Sum.inl (A.chain.index k)) j.castSucc = _
  rw [Fin.lastCases_castSucc]

theorem closureChain_curve_cs (j : Fin (A.n + 1)) :
    (closureChain hcharts hr₁ hr₂ A τ hs hs0 hb).curve j.castSucc = A.chain.curve j := by
  change Fin.lastCases (motive := fun _ => ℝ → ℂ) (closureNeck A τ s) A.chain.curve j.castSucc = _
  rw [Fin.lastCases_castSucc]

theorem closureChain_index_last :
    (closureChain hcharts hr₁ hr₂ A τ hs hs0 hb).index (Fin.last (A.n + 1)) = Sum.inr () := by
  change Fin.lastCases (motive := fun _ => (pairFib hcharts hr₁ hr₂ τ).ι) (Sum.inr ())
    (fun k => Sum.inl (A.chain.index k)) (Fin.last (A.n + 1)) = _
  rw [Fin.lastCases_last]

theorem closureChain_curve_last :
    (closureChain hcharts hr₁ hr₂ A τ hs hs0 hb).curve (Fin.last (A.n + 1)) = closureNeck A τ s := by
  change Fin.lastCases (motive := fun _ => ℝ → ℂ) (closureNeck A τ s) A.chain.curve
    (Fin.last (A.n + 1)) = _
  rw [Fin.lastCases_last]

include hs hs0 in
theorem closureNeck_deriv (t : ℝ) : deriv (closureNeck A τ s) t =
    (herm' (cβ₀ A s) (cβ₁ A s) t : ℂ) *
      (neckCrossing τ r (herm (cβ₀ A s) (cβ₁ A s) t) * (nL s r : ℂ)) := by
  rw [(closureNeck_hasDerivAt A τ t).deriv, crossingLog_real τ hs hs0 r hr]

theorem closure_regular : ∀ k, ∀ t ∈ uIcc (0 : ℝ) 1,
    deriv ((closureChain hcharts hr₁ hr₂ A τ hs hs0 hb).curve k) t ≠ 0 := by
  intro k t ht
  induction k using Fin.lastCases with
  | last =>
    rw [closureChain_curve_last, closureNeck_deriv A τ hs hs0]
    have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using ht
    have hh := herm'_pos (cβ₀_pos A τ hs hs0) (cβ₁_pos A τ hs hs0) hb ht'
    have hL := (closure_nL_neg A τ hs hs0).ne
    refine mul_ne_zero (by exact_mod_cast hh.ne') (mul_ne_zero (neckCrossing_ne_zero _ _ _) ?_)
    exact_mod_cast hL
  | cast j =>
    rw [closureChain_curve_cs]
    exact A.regular j t ht

end Closure

/-! ### The C¹ junctions -/

section Junctions

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] [CompactSpace X]
variable {S : FiniteHolAtlas X} {R : BaseCharts X} {r₁ r₂ : S.ι}
variable (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
variable (hr₁ : S.chart r₁ = R.first) (hr₂ : S.chart r₂ = R.second)
variable {r : ℝ} {hr : 1 / 4 < r} {hr1 : r < 1} (A : ArcGeom S R r hr hr1)
variable (τ : Parameter)

/-- At the end of the arc, the neck coordinate of the arc has velocity `−v_F`. -/
theorem arc_finish_neck_deriv :
    deriv (transition (pairFib hcharts hr₁ hr₂ τ).chart (Sum.inl (A.chain.index (Fin.last A.n)))
        (Sum.inr ())) (A.chain.curve (Fin.last A.n) 1) * deriv (A.chain.curve (Fin.last A.n)) 1 =
      -(A.vF : ℂ) := by
  set F := pairFib hcharts hr₁ hr₂ τ
  set i := A.chain.index (Fin.last A.n)
  set c := A.chain.curve (Fin.last A.n)
  set e := (openAtlas S R.exterior R.exterior_nonempty).chart i
  have hc1 : c 1 ∈ e.target := A.chain.mem _ (by simp)
  have hx1 : e.symm (c 1) = firstCutPoint R r hr hr1 := A.finish_eq
  have hfb : firstCutPoint R r hr hr1 ∈ (firstBranch R τ).source :=
    firstCutPoint_branch R τ r hr hr1
  have hsrc : c 1 ∈ (transition F.chart (Sum.inl i) (Sum.inr ())).source := by
    refine ⟨hc1, ?_⟩
    change (F.chart (Sum.inl i)).symm (c 1) ∈ (F.chart (Sum.inr ())).source
    rw [pairFib_inl_symm, hx1, glue_first R τ _ hfb]
    exact pairFib_neck_mem_source hcharts hr₁ hr₂ τ _
  have hT := transition_hasDerivAt F.chart F.holo (Sum.inl i) (Sum.inr ()) hsrc
  have hcd : HasDerivAt c (deriv c 1) 1 :=
    ((A.chain.smooth _).differentiable (by norm_num) 1).hasDerivAt
  have hcomp := hT.comp (1 : ℝ) hcd
  have hxc : ContinuousAt (fun t => e.symm (c t)) 1 :=
    (e.continuousAt_symm hc1).comp (A.chain.smooth _).continuous.continuousAt
  have hev1 : ∀ᶠ t in 𝓝 (1 : ℝ), e.symm (c t) ∈ (firstBranch R τ).source := by
    apply hxc.preimage_mem_nhds
    rw [hx1]
    exact (firstBranch R τ).open_source.mem_nhds hfb
  have heq : (fun t => R.first ((e.symm (c t) : R.exterior) : X)) =ᶠ[𝓝 (1 : ℝ)]
      (transition F.chart (Sum.inl i) (Sum.inr ())) ∘ c := by
    filter_upwards [hev1] with t ht
    change _ = F.chart (Sum.inr ()) ((F.chart (Sum.inl i)).symm (c t))
    rw [pairFib_inl_symm, pairFib_inr_first hcharts hr₁ hr₂ τ _ ht]
  have h2 := (hcomp.congr_of_eventuallyEq heq).hasDerivWithinAt (s := Iic 1)
  exact (uniqueDiffWithinAt_Iic (1 : ℝ)).eq_deriv _ h2 A.vF_spec

/-- At the start of the arc, the neck coordinate of the arc has velocity `−τ v_S / r²`. -/
theorem arc_start_neck_deriv :
    deriv (transition (pairFib hcharts hr₁ hr₂ τ).chart (Sum.inl (A.chain.index 0))
        (Sum.inr ())) (A.chain.curve 0 0) * deriv (A.chain.curve 0) 0 =
      -(τ.value * A.vS) / (r : ℂ) ^ 2 := by
  set F := pairFib hcharts hr₁ hr₂ τ
  set i := A.chain.index 0
  set c := A.chain.curve 0
  set e := (openAtlas S R.exterior R.exterior_nonempty).chart i
  have hc0 : c 0 ∈ e.target := A.chain.mem _ (by simp)
  have hx0 : e.symm (c 0) = secondCutPoint R r hr hr1 := A.start_eq
  have hsb : secondCutPoint R r hr hr1 ∈ (secondBranch R τ).source :=
    secondCutPoint_branch R τ r hr hr1
  have hsrc : c 0 ∈ (transition F.chart (Sum.inl i) (Sum.inr ())).source := by
    refine ⟨hc0, ?_⟩
    change (F.chart (Sum.inl i)).symm (c 0) ∈ (F.chart (Sum.inr ())).source
    rw [pairFib_inl_symm, hx0, glue_second R τ _ hsb]
    exact pairFib_neck_mem_source hcharts hr₁ hr₂ τ _
  have hT := transition_hasDerivAt F.chart F.holo (Sum.inl i) (Sum.inr ()) hsrc
  have hcd : HasDerivAt c (deriv c 0) 0 :=
    ((A.chain.smooth _).differentiable (by norm_num) 0).hasDerivAt
  have hcomp := hT.comp (0 : ℝ) hcd
  have hxc : ContinuousAt (fun t => e.symm (c t)) 0 :=
    (e.continuousAt_symm hc0).comp (A.chain.smooth _).continuous.continuousAt
  have hev1 : ∀ᶠ t in 𝓝 (0 : ℝ), e.symm (c t) ∈ (secondBranch R τ).source := by
    apply hxc.preimage_mem_nhds
    rw [hx0]
    exact (secondBranch R τ).open_source.mem_nhds hsb
  have heq : (fun t => τ.value / R.second ((e.symm (c t) : R.exterior) : X)) =ᶠ[𝓝 (0 : ℝ)]
      (transition F.chart (Sum.inl i) (Sum.inr ())) ∘ c := by
    filter_upwards [hev1] with t ht
    change _ = F.chart (Sum.inr ()) ((F.chart (Sum.inl i)).symm (c t))
    rw [pairFib_inl_symm, pairFib_inr_second hcharts hr₁ hr₂ τ _ ht]
  have h2 := (hcomp.congr_of_eventuallyEq heq).hasDerivWithinAt (s := Ici 0)
  have hG0 : R.second ((e.symm (c 0) : R.exterior) : X) = (r : ℂ) := by
    rw [hx0]; exact secondCutPoint_coordinate R r hr hr1
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast (by linarith : r ≠ 0)
  have h3 := (hasDerivWithinAt_const (0 : ℝ) (Ici 0) τ.value).div A.vS_spec
    (by rw [hG0]; exact hr0)
  have h4 := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ h2 h3
  rw [h4, hG0]
  ring

end Junctions

/-! ### The C¹ conditions of the closure -/

section Smooth

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] [CompactSpace X]
variable {S : FiniteHolAtlas X} {R : BaseCharts X} {r₁ r₂ : S.ι}
variable (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
variable (hr₁ : S.chart r₁ = R.first) (hr₂ : S.chart r₂ = R.second)
variable {r : ℝ} {hr : 1 / 4 < r} {hr1 : r < 1} (A : ArcGeom S R r hr hr1)
variable (τ : Parameter) {s : ℝ} (hs : τ.value = s) (hs0 : 0 < s)
variable (hb : cβ₀ A s + cβ₁ A s ≤ 3)

theorem closure_join : ∀ k : Fin (A.n + 1),
    deriv (transition (pairFib hcharts hr₁ hr₂ τ).chart
        ((closureChain hcharts hr₁ hr₂ A τ hs hs0 hb).index k.castSucc)
        ((closureChain hcharts hr₁ hr₂ A τ hs hs0 hb).index k.succ))
        ((closureChain hcharts hr₁ hr₂ A τ hs hs0 hb).curve k.castSucc 1) *
      deriv ((closureChain hcharts hr₁ hr₂ A τ hs hs0 hb).curve k.castSucc) 1 =
      deriv ((closureChain hcharts hr₁ hr₂ A τ hs hs0 hb).curve k.succ) 0 := by
  intro k
  induction k using Fin.lastCases with
  | last =>
    rw [Fin.succ_last, closureChain_index_cs, closureChain_index_last, closureChain_curve_cs,
      closureChain_curve_last, arc_finish_neck_deriv, closureNeck_deriv A τ hs hs0, herm'_zero,
      herm_zero, neckCrossing_zero τ r (by linarith), cβ₀]
    have hL : (nL s r : ℂ) ≠ 0 := by exact_mod_cast (closure_nL_neg A τ hs hs0).ne
    have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast (by linarith : r ≠ 0)
    push_cast
    field_simp
  | cast j =>
    rw [Fin.succ_castSucc, closureChain_index_cs, closureChain_index_cs, closureChain_curve_cs,
      closureChain_curve_cs, pairFib_transition_inl]
    exact A.velocity_join j

theorem closure_seam :
    deriv (transition (pairFib hcharts hr₁ hr₂ τ).chart
        ((closureChain hcharts hr₁ hr₂ A τ hs hs0 hb).index (Fin.last (A.n + 1)))
        ((closureChain hcharts hr₁ hr₂ A τ hs hs0 hb).index 0))
        ((closureChain hcharts hr₁ hr₂ A τ hs hs0 hb).curve (Fin.last (A.n + 1)) 1) *
      deriv ((closureChain hcharts hr₁ hr₂ A τ hs hs0 hb).curve (Fin.last (A.n + 1))) 1 =
      deriv ((closureChain hcharts hr₁ hr₂ A τ hs hs0 hb).curve 0) 0 := by
  rw [← Fin.castSucc_zero, closureChain_index_last, closureChain_index_cs,
    closureChain_curve_last, closureChain_curve_cs]
  set F := pairFib hcharts hr₁ hr₂ τ
  set i := A.chain.index 0
  set c := A.chain.curve 0
  set e := (openAtlas S R.exterior R.exterior_nonempty).chart i
  have hr0 : 0 < r := by linarith
  have hc0 : c 0 ∈ e.target := A.chain.mem _ (by simp)
  have hx0 : e.symm (c 0) = secondCutPoint R r hr hr1 := A.start_eq
  have hz1m : neckCrossing τ r 1 ∈ τ.neck :=
    neckCrossing_mem τ r hr0 hr1 (by linarith [τ.small]) (by norm_num)
  have hsrc : closureNeck A τ s 1 ∈ (transition F.chart (Sum.inr ()) (Sum.inl i)).source := by
    rw [closureNeck_one]
    refine ⟨pairFib_inr_target hcharts hr₁ hr₂ τ hz1m, ?_⟩
    change (F.chart (Sum.inr ())).symm (neckCrossing τ r 1) ∈ (F.chart (Sum.inl i)).source
    rw [neck_crossing_chart_finish R τ S hcharts _ _ r hr hr1, ← hx0, ← pairFib_inl_symm]
    exact (F.chart (Sum.inl i)).map_target hc0
  have hval : transition F.chart (Sum.inr ()) (Sum.inl i) (closureNeck A τ s 1) = c 0 := by
    rw [closureNeck_one]
    change F.chart (Sum.inl i) ((F.chart (Sum.inr ())).symm (neckCrossing τ r 1)) = c 0
    rw [neck_crossing_chart_finish R τ S hcharts _ _ r hr hr1, ← hx0, pairFib_inl_apply]
    exact e.right_inv hc0
  have hinv := transition_deriv_inverse F.chart F.holo (Sum.inr ()) (Sum.inl i) hsrc
  rw [hval] at hinv
  have haux := arc_start_neck_deriv hcharts hr₁ hr₂ A τ
  have hnk : deriv (closureNeck A τ s) 1 = -(τ.value * A.vS) / (r : ℂ) ^ 2 := by
    rw [closureNeck_deriv A τ hs hs0, herm'_one, herm_one, neckCrossing_one τ r hr0, cβ₁, hs]
    have hL : (nL s r : ℂ) ≠ 0 := by exact_mod_cast (closure_nL_neg A τ hs hs0).ne
    have hr0' : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
    push_cast
    field_simp
  rw [hnk, ← haux]
  linear_combination (deriv c 0) * hinv

end Smooth

/-! ### Embeddedness of the closure -/

section Embed

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] [CompactSpace X]
variable {S : FiniteHolAtlas X} {R : BaseCharts X} {r₁ r₂ : S.ι}
variable (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
variable (hr₁ : S.chart r₁ = R.first) (hr₂ : S.chart r₂ = R.second)
variable {r : ℝ} {hr : 1 / 4 < r} {hr1 : r < 1} (A : ArcGeom S R r hr hr1)
variable (τ : Parameter) {s : ℝ} (hs : τ.value = s) (hs0 : 0 < s)
variable (hb : cβ₀ A s + cβ₁ A s ≤ 3)

/-- The real value of the neck segment. -/
def closureRho (s : ℝ) (t : ℝ) : ℝ := r * Real.exp (nL s r * herm (cβ₀ A s) (cβ₁ A s) t)

include hs hs0 in
theorem closureNeck_real (t : ℝ) : closureNeck A τ s t = (closureRho A s t : ℂ) := by
  rw [closureNeck, neckCrossing_real τ hs hs0 r hr]
  rfl

include hs hs0 hb in
theorem closureRho_inj {a c : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1)
    (h : closureRho A s a = closureRho A s c) : a = c := by
  have hr0 : 0 < r := by linarith
  unfold closureRho at h
  have h1 := Real.exp_injective (mul_left_cancel₀ hr0.ne' h)
  have h2 := mul_left_cancel₀ (closure_nL_neg A τ hs hs0).ne h1
  exact (herm_strictMonoOn (cβ₀_pos A τ hs hs0) (cβ₁_pos A τ hs hs0) hb).injOn ha hc h2

include hs hs0 hb in
theorem closureRho_bounds {c : ℝ} (hc : c ∈ Ico (0 : ℝ) 1) :
    s / r < closureRho A s c ∧ closureRho A s c ≤ r ∧
      (closureRho A s c = r → c = 0) := by
  have hr0 : 0 < r := by linarith
  have hL := closure_nL_neg A τ hs hs0
  have hh := herm_mem (cβ₀_pos A τ hs hs0) (cβ₁_pos A τ hs hs0) hb (Ico_subset_Icc_self hc)
  have hlt := herm_lt_one (cβ₀_pos A τ hs hs0) (cβ₁_pos A τ hs hs0) hb hc
  set h := herm (cβ₀ A s) (cβ₁ A s) c with hhdef
  have hexpL : Real.exp (nL s r) = s / r ^ 2 := by
    rw [nL, Real.exp_sub, Real.exp_log hs0, show 2 * Real.log r = Real.log (r ^ 2) by
      rw [Real.log_pow]; push_cast; ring, Real.exp_log (by positivity)]
  refine ⟨?_, ?_, ?_⟩
  · unfold closureRho
    have : Real.exp (nL s r) < Real.exp (nL s r * h) := by
      apply Real.exp_lt_exp.mpr
      nlinarith
    rw [hexpL] at this
    have e : s / r = r * (s / r ^ 2) := by field_simp
    rw [e]
    exact mul_lt_mul_of_pos_left (by rw [← hhdef]; exact this) hr0
  · unfold closureRho
    have : Real.exp (nL s r * h) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hh.1])
    rw [← hhdef]
    nlinarith
  · intro hρ
    unfold closureRho at hρ
    rw [← hhdef] at hρ
    have h1 : Real.exp (nL s r * h) = 1 := by
      have := mul_left_cancel₀ hr0.ne' (hρ.trans (mul_one r).symm)
      exact this
    have h2 : nL s r * h = 0 := by
      have := Real.exp_eq_one_iff (nL s r * h) |>.mp h1
      exact this
    have h3 : h = 0 := (mul_eq_zero.mp h2).resolve_left hL.ne
    have h4 : herm (cβ₀ A s) (cβ₁ A s) c = herm (cβ₀ A s) (cβ₁ A s) 0 := by
      rw [herm_zero]; exact h3
    exact (herm_strictMonoOn (cβ₀_pos A τ hs hs0) (cβ₁_pos A τ hs hs0) hb).injOn
      (Ico_subset_Icc_self hc) ⟨le_rfl, zero_le_one⟩ h4

theorem arc_mem_image (j : Fin (A.n + 1)) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    ((((openAtlas S R.exterior R.exterior_nonempty).chart (A.chain.index j)).symm
      (A.chain.curve j a) : R.exterior) : X) ∈ A.image := by
  refine mem_iUnion.mpr ⟨j, a, ha, ?_⟩
  exact (openChart_symm_val S R.exterior R.exterior_nonempty _
    (A.chain.mem j (by simpa only [uIcc_of_le zero_le_one] using ha))).symm

include hs hs0 hb in
/-- **No arc point is glued to a point of the neck segment.** -/
theorem arc_ne_closureNeck (j : Fin (A.n + 1)) {a c : ℝ} (ha : a ∈ Ico (0 : ℝ) 1)
    (hc : c ∈ Ico (0 : ℝ) 1) (hz : closureNeck A τ s c ∈ τ.neck) :
    exteriorInclusion R τ (((openAtlas S R.exterior R.exterior_nonempty).chart
        (A.chain.index j)).symm (A.chain.curve j a)) ≠
      neckInclusion R τ ⟨closureNeck A τ s c, hz⟩ := by
  intro h
  set x := ((openAtlas S R.exterior R.exterior_nonempty).chart (A.chain.index j)).symm
    (A.chain.curve j a) with hxdef
  have hxm : (x : X) ∈ A.image := arc_mem_image A j (Ico_subset_Icc_self ha)
  obtain ⟨hov, hval⟩ := (OpenGluing.left_eq_right (overlap R τ) x _).mp h
  obtain ⟨hlo, hhi, heq⟩ := closureRho_bounds A τ hs hs0 hb hc
  set ρ := closureRho A s c with hρ
  have hnk : closureNeck A τ s c = (ρ : ℂ) := closureNeck_real A τ hs hs0 c
  have hr0 : 0 < r := by linarith
  have hρpos : 0 < ρ := lt_of_le_of_lt (div_nonneg hs0.le hr0.le) hlo
  rw [overlap_source] at hov
  rcases hov with hf | hsec
  · rw [overlap_first R τ x hf] at hval
    have hv1 := congrArg Subtype.val hval
    rw [firstBranch_apply _ _ _ hf] at hv1
    dsimp only at hv1
    rw [hnk] at hv1
    obtain ⟨hsrc, -⟩ := firstBranch_source R τ x hf
    have hsym : R.first.symm (ρ : ℂ) = (x : X) := by rw [← hv1]; exact R.first.left_inv hsrc
    rcases lt_or_eq_of_le hhi with hlt | heqr
    · exact A.avoid_first ρ hρpos.le hlt (hsym ▸ hxm)
    · have hfin : x = A.chain.finish := by
        rw [A.finish_eq]
        apply Subtype.ext
        rw [← hsym, heqr]
        rfl
      exact A.finish_ne j a ha hfin
  · rw [overlap_second R τ x hsec] at hval
    have hv1 := congrArg Subtype.val hval
    rw [secondBranch_apply _ _ _ hsec] at hv1
    dsimp only at hv1
    rw [hnk, hs] at hv1
    obtain ⟨hsrc, -⟩ := secondBranch_source R τ x hsec
    have hB0 : R.second x ≠ 0 := by
      intro h0; rw [h0, div_zero] at hv1
      have : ρ = 0 := by exact_mod_cast hv1.symm
      linarith
    have hBx : R.second x = ((s / ρ : ℝ) : ℂ) := by
      have hρC : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρpos.ne'
      rw [div_eq_iff hB0] at hv1
      push_cast
      rw [eq_div_iff hρC]
      linear_combination -hv1
    have hsym : R.second.symm ((s / ρ : ℝ) : ℂ) = (x : X) := by
      rw [← hBx]; exact R.second.left_inv hsrc
    have hlt : s / ρ < r := by
      rw [div_lt_iff₀ hρpos]
      rw [div_lt_iff₀ hr0] at hlo
      linarith
    exact A.avoid_second (s / ρ) (div_nonneg hs0.le hρpos.le) hlt (hsym ▸ hxm)

theorem closure_pt_cs (j : Fin (A.n + 1)) (t : ℝ) :
    ((pairFib hcharts hr₁ hr₂ τ).chart ((closureChain hcharts hr₁ hr₂ A τ hs hs0 hb).index
        j.castSucc)).symm ((closureChain hcharts hr₁ hr₂ A τ hs hs0 hb).curve j.castSucc t) =
      exteriorInclusion R τ (((openAtlas S R.exterior R.exterior_nonempty).chart
        (A.chain.index j)).symm (A.chain.curve j t)) := by
  rw [closureChain_index_cs, closureChain_curve_cs]
  rfl

theorem closure_pt_last {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ((pairFib hcharts hr₁ hr₂ τ).chart ((closureChain hcharts hr₁ hr₂ A τ hs hs0 hb).index
        (Fin.last (A.n + 1)))).symm
        ((closureChain hcharts hr₁ hr₂ A τ hs hs0 hb).curve (Fin.last (A.n + 1)) t) =
      neckInclusion R τ ⟨closureNeck A τ s t, closureNeck_mem A τ hs hs0 hb ht⟩ := by
  rw [closureChain_index_last, closureChain_curve_last]
  exact pairFib_inr_symm hcharts hr₁ hr₂ τ _

theorem closure_injective : ∀ (k l : Fin (A.n + 1 + 1)) (a c : ℝ), a ∈ Ico (0 : ℝ) 1 →
    c ∈ Ico (0 : ℝ) 1 →
    ((pairFib hcharts hr₁ hr₂ τ).chart ((closureChain hcharts hr₁ hr₂ A τ hs hs0 hb).index k)).symm
        ((closureChain hcharts hr₁ hr₂ A τ hs hs0 hb).curve k a) =
      ((pairFib hcharts hr₁ hr₂ τ).chart
        ((closureChain hcharts hr₁ hr₂ A τ hs hs0 hb).index l)).symm
        ((closureChain hcharts hr₁ hr₂ A τ hs hs0 hb).curve l c) →
    k = l ∧ a = c := by
  intro k l a c ha hc h
  induction k using Fin.lastCases with
  | last =>
    induction l using Fin.lastCases with
    | last =>
      rw [closure_pt_last hcharts hr₁ hr₂ A τ hs hs0 hb (Ico_subset_Icc_self ha),
        closure_pt_last hcharts hr₁ hr₂ A τ hs hs0 hb (Ico_subset_Icc_self hc)] at h
      have h' := congrArg Subtype.val (OpenGluing.right_injective _ h)
      dsimp only at h'
      rw [closureNeck_real A τ hs hs0, closureNeck_real A τ hs hs0] at h'
      exact ⟨rfl, closureRho_inj A τ hs hs0 hb (Ico_subset_Icc_self ha) (Ico_subset_Icc_self hc)
        (by exact_mod_cast h')⟩
    | cast j =>
      rw [closure_pt_last hcharts hr₁ hr₂ A τ hs hs0 hb (Ico_subset_Icc_self ha),
        closure_pt_cs] at h
      exact absurd h.symm (arc_ne_closureNeck A τ hs hs0 hb j hc ha _)
  | cast i =>
    induction l using Fin.lastCases with
    | last =>
      rw [closure_pt_cs, closure_pt_last hcharts hr₁ hr₂ A τ hs hs0 hb (Ico_subset_Icc_self hc)] at h
      exact absurd h (arc_ne_closureNeck A τ hs hs0 hb i ha hc _)
    | cast j =>
      rw [closure_pt_cs, closure_pt_cs] at h
      obtain ⟨rfl, rfl⟩ := A.injective i j a c ha hc (OpenGluing.left_injective _ h)
      exact ⟨rfl, rfl⟩

/-- **The neck closure of the arc, as an embedded C¹ loop of the fibre.** -/
def closureLoop : ArithCoh.Theta.EmbeddedLoop (pairFib hcharts hr₁ hr₂ τ) where
  len := A.n + 1
  chain := closureChain hcharts hr₁ hr₂ A τ hs hs0 hb
  closed := closureChain_closed hcharts hr₁ hr₂ A τ hs hs0 hb
  regular := closure_regular hcharts hr₁ hr₂ A τ hs hs0 hb
  velocity_join := closure_join hcharts hr₁ hr₂ A τ hs hs0 hb
  velocity_seam := closure_seam hcharts hr₁ hr₂ A τ hs hs0 hb
  injective := closure_injective hcharts hr₁ hr₂ A τ hs hs0 hb

theorem closureLoop_chain :
    (closureLoop hcharts hr₁ hr₂ A τ hs hs0 hb).chain = closureChain hcharts hr₁ hr₂ A τ hs hs0 hb :=
  rfl

/-- **The loop is a neck closure of the arc.** -/
theorem closureLoop_closes :
    Closes hcharts hr₁ hr₂ A τ (closureLoop hcharts hr₁ hr₂ A τ hs hs0 hb) := by
  refine ⟨rfl, fun k => ⟨?_, ?_⟩, ?_, herm (cβ₀ A s) (cβ₁ A s), herm_zero _ _, herm_one _ _,
    herm_contDiff _ _, herm_strictMonoOn (cβ₀_pos A τ hs hs0) (cβ₁_pos A τ hs hs0) hb, ?_⟩
  · exact closureChain_index_cs hcharts hr₁ hr₂ A τ hs hs0 hb k
  · exact closureChain_curve_cs hcharts hr₁ hr₂ A τ hs hs0 hb k
  · exact closureChain_index_last hcharts hr₁ hr₂ A τ hs hs0 hb
  · exact closureChain_curve_last hcharts hr₁ hr₂ A τ hs hs0 hb

end Embed

/-! ### Small parameters -/

section Small

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] [CompactSpace X]
variable {S : FiniteHolAtlas X} {R : BaseCharts X}
variable {r : ℝ} {hr : 1 / 4 < r} {hr1 : r < 1} (A : ArcGeom S R r hr hr1)

/-- For small positive `s`, the Hermite slopes of the closure satisfy `β₀ + β₁ ≤ 3`. -/
theorem exists_slopes_le : ∃ ε > 0, ∀ s : ℝ, 0 < s → s < ε → s < r ^ 2 →
    cβ₀ A s + cβ₁ A s ≤ 3 := by
  have hr0 : 0 < r := by linarith
  set K := 2 * Real.log r - (A.vF + A.vS) / (3 * r)
  refine ⟨Real.exp K, Real.exp_pos K, fun s hs0 hsε hsr => ?_⟩
  have hlog : Real.log s < K := by
    rw [← Real.exp_lt_exp, Real.exp_log hs0]; exact hsε
  have hL := nL_neg hs0 hsr
  have hL' : nL s r < -(A.vF + A.vS) / (3 * r) := by
    unfold nL
    have : -(A.vF + A.vS) / (3 * r) = -((A.vF + A.vS) / (3 * r)) := by ring
    rw [this]
    linarith
  have hpos : 0 < r * -nL s r := mul_pos hr0 (by linarith)
  have hsum : cβ₀ A s + cβ₁ A s = (A.vF + A.vS) / (r * -nL s r) := by
    unfold cβ₀ cβ₁
    have : r * nL s r ≠ 0 := (mul_neg_of_pos_of_neg hr0 hL).ne
    field_simp
    ring
  rw [hsum, div_le_iff₀ hpos]
  have h3 : (A.vF + A.vS) < 3 * r * -nL s r := by
    have := mul_lt_mul_of_pos_left hL' (by positivity : (0 : ℝ) < 3 * r)
    have e : 3 * r * (-(A.vF + A.vS) / (3 * r)) = -(A.vF + A.vS) := by field_simp
    rw [e] at this
    linarith
  linarith

end Small

/-! ### The residual `NeckClosing` -/

/-- The value of the `m`-th base parameter of a level is real positive. -/
theorem base_parameter_value {g d : ℕ} (L : TowerLevel g d) (T : TowerFay L) (m : ℕ) :
    (T.base.N.parameter m).value =
      ((1 / (((m + commonCutoff (PairZero.nseedRegions T.base.N) : ℕ) : ℝ) + 1) : ℝ) : ℂ) := by
  change parameterValue (m + commonCutoff (PairZero.nseedRegions T.base.N)) = _
  unfold parameterValue
  push_cast
  ring

/-- **Residual `NeckClosing`, proved**: for all large `m` the base arc has the embedded neck
closure `closureLoop` on the `m`-th fibre. -/
theorem neckClosing : NeckClosing := by
  intro g d L T
  set A := T.arcs.arcB.toArcGeom
  obtain ⟨ε, hε, hslope⟩ := exists_slopes_le A
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine Filter.eventually_atTop.mpr ⟨N, fun m hm => ?_⟩
  set c := commonCutoff (PairZero.nseedRegions T.base.N)
  set s : ℝ := 1 / (((m + c : ℕ) : ℝ) + 1) with hsdef
  have hs := base_parameter_value L T.toTowerFay m
  have hs0 : 0 < s := by positivity
  have hsε : s < ε := by
    refine lt_of_le_of_lt ?_ hN
    rw [hsdef]
    apply one_div_le_one_div_of_le (by positivity)
    have : (N : ℝ) ≤ ((m + c : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ m + c)
    linarith
  have hb := hslope s hs0 hsε (s_lt_r_sq _ hs _ T.base.hr)
  exact ⟨closureLoop L.hcharts L.he₁ L.he₂ A (T.base.N.parameter m) hs hs0 hb,
    closureLoop_closes L.hcharts L.he₁ L.he₂ A (T.base.N.parameter m) hs hs0 hb⟩

end ArithCoh.Jorgenson.Degeneration.TowerFay2
