module

public import RequestProject.Theta.Surface.AtlasIndependence
public import RequestProject.Theta.Surface.PartitionIndependence
public import RequestProject.Theta.Surface.Positivity
public import RequestProject.Theta.Surface.FiniteDimensional
public import RequestProject.Theta.Core.Statements
public import RequestProject.Jorgenson.Degeneration.FibreMarkingPeriods

/-!
# Transfer of holomorphic forms, chains, periods and markings along a sub-atlas

Let `U, S` be finite holomorphic atlases on the same space `M`, with `e : S.ι → U.ι` and
`S.chart i = U.chart (e i)` (`S` is a covering sub-atlas of `U`, up to reindexing). Typical case:
`U` = the plumbed genus-2 fibre with the two extra reserved charts of the (3,2) pair, `S` = the
plumbed genus-2 fibre of the (2,1) pair.

* `subRes he : holForms U →ₗ[ℂ] holForms S` (restriction), injective; on compact Hausdorff `M`
  a linear isomorphism `subResEquiv he`, and `genus S = genus U` (`sub_genus`);
* `subPushChain he C`: a chart chain of `S` read in `U` (same curves), with
  `chartChainIntegral U (subPushChain he C) f = chartChainIntegral S C (subRes he f)`
  (`sub_pushChain_integral`), and the pushed loops `subPushLoop`, `subPushImmersed`,
  `subPushEmbedded`;
* given a *retraction* `r : U.ι → S.ι` with `(U.chart k).source ⊆ (S.chart (r k)).source`,
  `subPullChain`: a chart chain of `U` re-expressed in `S` (curves transported by the chart
  transitions and cut off by a bump outside `[0,1]`), with
  `chartChainIntegral S (subPullChain …) (subRes he f) = chartChainIntegral U C f`;
* the pushed chart partition `subPushPartition` and
  `formInner U (subPushPartition P) f g = formInner S P (subRes f) (subRes g)`;
* **`subPushMarking`**: a symplectic marking of `S` gives a symplectic marking of `U` (pushed
  loops), with the same normalized period matrices (`sub_isNormalizedPeriodMatrix_iff`) and
  hence the same period matrix (`sub_periodMatrix`).
-/

@[expose] public noncomputable section

open Set Topology Filter
open scoped ComplexConjugate ContDiff

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.PairOne

open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.Differentials ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Theta

universe u

variable {M : Type u} [TopologicalSpace M]

/-- A `C¹` curve that agrees with `F ∘ γ`, together with its derivative, on `[0, 1]`, when `γ`
maps `[0, 1]` into an open set on which `F` is holomorphic. -/
theorem exists_C1_cutoff (γ : ℝ → ℂ) (hγ : ContDiff ℝ 1 γ) {V : Set ℂ} (hV : IsOpen V)
    (hmem : MapsTo γ (uIcc (0 : ℝ) 1) V) (F : ℂ → ℂ) (hF : DifferentiableOn ℂ F V) :
    ∃ g : ℝ → ℂ, ContDiff ℝ 1 g ∧ ∀ t ∈ uIcc (0 : ℝ) 1, g t = F (γ t) ∧
      deriv g t = deriv (F ∘ γ) t := by
  set W := γ ⁻¹' V
  have hW : IsOpen W := hV.preimage hγ.continuous
  have hsub : Icc (0 : ℝ) 1 ⊆ W := fun t ht => hmem (by rwa [uIcc_of_le zero_le_one])
  obtain ⟨δ, hδ, hδW⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_thickening_subset_open hW
    hsub
  -- the closed ball of radius `1/2 + δ/2` around `1/2` lies in the thickening
  have hball : Metric.closedBall (1 / 2 : ℝ) (1 / 2 + δ / 2) ⊆ W := by
    intro t ht
    apply hδW
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at ht
    rw [Metric.mem_thickening_iff]
    refine ⟨max 0 (min 1 t), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, ?_⟩
    rw [Real.dist_eq, abs_lt]
    constructor
    · rcases le_total t 1 with h1 | h1
      · rw [min_eq_right h1]
        rcases le_total 0 t with h0 | h0
        · rw [max_eq_right h0]; linarith
        · rw [max_eq_left h0]; linarith
      · rw [min_eq_left h1, max_eq_right zero_le_one]; linarith
    · rcases le_total t 1 with h1 | h1
      · rw [min_eq_right h1]
        rcases le_total 0 t with h0 | h0
        · rw [max_eq_right h0]; linarith
        · rw [max_eq_left h0]; linarith
      · rw [min_eq_left h1, max_eq_right zero_le_one]; linarith
  let φ : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 2 + δ / 4, 1 / 2 + δ / 2, by positivity, by linarith⟩
  have hFγ : ∀ t ∈ W, ContDiffAt ℝ 1 (F ∘ γ) t := by
    intro t ht
    have hFa : ContDiffAt ℂ 1 F (γ t) :=
      (hF.analyticAt (hV.mem_nhds ht)).contDiffAt
    exact (hFa.restrict_scalars ℝ).comp t (hγ.contDiffAt)
  refine ⟨fun t => (φ t : ℂ) * F (γ t), ?_, fun t ht => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro t
    by_cases ht : t ∈ tsupport φ
    · have htW : t ∈ W := by
        rw [φ.tsupport_eq] at ht; exact hball ht
      exact ((Complex.ofRealCLM.contDiff.comp (φ.contDiff (n := 1))).contDiffAt).mul
        (hFγ t htW)
    · have h0 : (fun t => (φ t : ℂ) * F (γ t)) =ᶠ[𝓝 t] fun _ => (0 : ℂ) := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp ht] with s hs
        simp [hs]
      exact contDiffAt_const.congr_of_eventuallyEq h0
  · rw [uIcc_of_le zero_le_one] at ht
    have hnear : (fun t => (φ t : ℂ) * F (γ t)) =ᶠ[𝓝 t] F ∘ γ := by
      have hb : Metric.ball (1 / 2 : ℝ) (1 / 2 + δ / 4) ∈ 𝓝 t := by
        apply Metric.isOpen_ball.mem_nhds
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [ht.1, ht.2]
      filter_upwards [hb] with s hs
      rw [φ.one_of_mem_closedBall (Metric.ball_subset_closedBall hs)]
      simp
    exact ⟨hnear.eq_of_nhds, hnear.deriv_eq⟩

variable {U S : FiniteHolAtlas M} {e : S.ι → U.ι} (he : ∀ i, S.chart i = U.chart (e i))

include he

theorem sub_transition (i j : S.ι) : transition S.chart i j = transition U.chart (e i) (e j) := by
  unfold transition; rw [he, he]

/-! ### Restriction of holomorphic forms -/

/-- Restriction of holomorphic forms from `U` to the sub-atlas `S`. -/
def subRes : holForms U →ₗ[ℂ] holForms S where
  toFun w := ⟨fun i => w.1 (e i), by
    refine ⟨fun i => ?_, fun i z hz => ?_, fun i j z hz => ?_⟩
    · rw [he]; exact w.2.1 (e i)
    · rw [he] at hz; exact w.2.2.1 (e i) z hz
    · rw [canonicalCocycle_coeff_of_mem _ hz]
      rw [sub_transition he] at hz ⊢
      have := w.2.2.2 (e i) (e j) z hz
      rw [canonicalCocycle_coeff_of_mem U hz] at this
      exact this⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem subRes_apply (w : holForms U) (i : S.ι) : (subRes he w).1 i = w.1 (e i) := rfl

theorem subRes_injective : Function.Injective (subRes he) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro w hw
  have h0 : ∀ i z, w.1 (e i) z = 0 := fun i z => by
    have := congrFun (congrFun (congrArg Subtype.val hw) i) z
    simpa using this
  refine Subtype.ext (funext fun k => funext fun z => ?_)
  change w.1 k z = 0
  by_cases hz : z ∈ (U.chart k).target
  · obtain ⟨i, hi⟩ := S.cover ((U.chart k).symm z)
    rw [he] at hi
    have hsrc : z ∈ (transition U.chart k (e i)).source := ⟨hz, hi⟩
    rw [w.2.2.2 k (e i) z hsrc, h0, mul_zero]
  · exact w.2.2.1 k z hz

theorem sub_genus : genus S = genus U := genus_eq_of_charts_eq U S e he

section Compact

variable [CompactSpace M] [T2Space M]

theorem subRes_bijective : Function.Bijective (subRes he) := by
  haveI := holForms_finiteDimensional (S := U)
  haveI := holForms_finiteDimensional (S := S)
  refine ⟨subRes_injective he, ?_⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (sub_genus he).symm).mp
    (subRes_injective he)

/-- Restriction to the sub-atlas is a linear isomorphism. -/
def subResEquiv : holForms U ≃ₗ[ℂ] holForms S :=
  LinearEquiv.ofBijective (subRes he) (subRes_bijective he)

@[simp] theorem subResEquiv_apply (w : holForms U) : subResEquiv he w = subRes he w := rfl

theorem subRes_subResEquiv_symm (η : holForms S) : subRes he ((subResEquiv he).symm η) = η :=
  (subResEquiv he).apply_symm_apply η

end Compact

/-! ### Pushing chains from `S` to `U` -/

/-- A chart chain of `S`, read in `U`. -/
def subPushChain {n : ℕ} (C : ChartChain S n) : ChartChain U n where
  index k := e (C.index k)
  curve := C.curve
  smooth := C.smooth
  mem k := by rw [← he]; exact C.mem k
  join k := by rw [← he, ← he]; exact C.join k

theorem subPushChain_start {n : ℕ} (C : ChartChain S n) : (subPushChain he C).start = C.start := by
  change (U.chart (e (C.index 0))).symm _ = (S.chart (C.index 0)).symm _
  rw [he]; rfl

theorem subPushChain_finish {n : ℕ} (C : ChartChain S n) :
    (subPushChain he C).finish = C.finish := by
  change (U.chart (e (C.index _))).symm _ = (S.chart (C.index _)).symm _
  rw [he]; rfl

theorem sub_pushChain_integral {n : ℕ} (C : ChartChain S n) (f : holForms U) :
    chartChainIntegral U (subPushChain he C) f = chartChainIntegral S C (subRes he f) := rfl

/-- A chart loop of `S`, read in `U`. -/
def subPushLoop (γ : ChartLoop S) : ChartLoop U where
  len := γ.len
  chain := subPushChain he γ.chain
  closed := by rw [subPushChain_start, subPushChain_finish]; exact γ.closed

theorem sub_pushLoop_integral (γ : ChartLoop S) (f : holForms U) :
    chainIntegral U (subPushLoop he γ) f = chainIntegral S γ (subRes he f) := rfl

/-- An immersed loop of `S`, read in `U`. -/
def subPushImmersed (γ : ImmersedLoop S) : ImmersedLoop U where
  toChartLoop := subPushLoop he γ.toChartLoop
  regular := γ.regular
  velocity_join k := by
    change deriv (transition U.chart (e _) (e _)) _ * _ = _
    rw [← sub_transition he]; exact γ.velocity_join k
  velocity_seam := by
    change deriv (transition U.chart (e _) (e _)) _ * _ = _
    rw [← sub_transition he]; exact γ.velocity_seam

/-- An embedded loop of `S`, read in `U`. -/
def subPushEmbedded (γ : EmbeddedLoop S) : EmbeddedLoop U where
  toImmersedLoop := subPushImmersed he γ.toImmersedLoop
  injective k l s t hs ht h := by
    change (U.chart (e _)).symm _ = (U.chart (e _)).symm _ at h
    rw [← he, ← he] at h
    exact γ.injective k l s t hs ht h

theorem subPushEmbedded_toChartLoop (γ : EmbeddedLoop S) :
    (subPushEmbedded he γ).toChartLoop = subPushLoop he γ.toChartLoop := rfl

/-! ### Pulling chains back from `U` to `S` -/

section Pull

variable {r : U.ι → S.ι} (hr : ∀ k, (U.chart k).source ⊆ (S.chart (r k)).source)

include hr

theorem sub_mapsTo_transition {n : ℕ} (C : ChartChain U n) (k : Fin (n + 1)) :
    MapsTo (C.curve k) (uIcc (0 : ℝ) 1)
      (transition U.chart (C.index k) (e (r (C.index k)))).source := by
  intro t ht
  refine ⟨C.mem k ht, ?_⟩
  have := hr (C.index k) ((U.chart (C.index k)).map_target (C.mem k ht))
  rw [he] at this
  exact this

/-- The transported curve of the `k`-th segment. -/
def subPullCurve {n : ℕ} (C : ChartChain U n) (k : Fin (n + 1)) : ℝ → ℂ :=
  (exists_C1_cutoff (C.curve k) (C.smooth k)
    (transition U.chart (C.index k) (e (r (C.index k)))).open_source
    (sub_mapsTo_transition he hr C k) _
    ((groupoid_contDiff (U.holo _ _)).differentiableOn (by simp))).choose

theorem subPullCurve_spec {n : ℕ} (C : ChartChain U n) (k : Fin (n + 1)) :
    ContDiff ℝ 1 (subPullCurve he hr C k) ∧ ∀ t ∈ uIcc (0 : ℝ) 1,
      subPullCurve he hr C k t = transition U.chart (C.index k) (e (r (C.index k))) (C.curve k t) ∧
      deriv (subPullCurve he hr C k) t =
        deriv (transition U.chart (C.index k) (e (r (C.index k))) ∘ C.curve k) t :=
  (exists_C1_cutoff (C.curve k) (C.smooth k)
    (transition U.chart (C.index k) (e (r (C.index k)))).open_source
    (sub_mapsTo_transition he hr C k) _
    ((groupoid_contDiff (U.holo _ _)).differentiableOn (by simp))).choose_spec

theorem subPullCurve_symm {n : ℕ} (C : ChartChain U n) (k : Fin (n + 1)) {t : ℝ}
    (ht : t ∈ uIcc (0 : ℝ) 1) :
    (S.chart (r (C.index k))).symm (subPullCurve he hr C k t) =
      (U.chart (C.index k)).symm (C.curve k t) := by
  rw [((subPullCurve_spec he hr C k).2 t ht).1, he]
  exact (U.chart (e (r (C.index k)))).left_inv (sub_mapsTo_transition he hr C k ht).2

/-- A chart chain of `U`, re-expressed in the sub-atlas `S`. -/
def subPullChain {n : ℕ} (C : ChartChain U n) : ChartChain S n where
  index k := r (C.index k)
  curve := subPullCurve he hr C
  smooth k := (subPullCurve_spec he hr C k).1
  mem k t ht := by
    rw [((subPullCurve_spec he hr C k).2 t ht).1, he]
    exact (U.chart _).map_source (sub_mapsTo_transition he hr C k ht).2
  join k := by
    rw [subPullCurve_symm he hr C _ (by simp), subPullCurve_symm he hr C _ (by simp)]
    exact C.join k

theorem subPullChain_start {n : ℕ} (C : ChartChain U n) : (subPullChain he hr C).start = C.start :=
  subPullCurve_symm he hr C 0 (by simp)

theorem subPullChain_finish {n : ℕ} (C : ChartChain U n) :
    (subPullChain he hr C).finish = C.finish :=
  subPullCurve_symm he hr C (Fin.last n) (by simp)

theorem sub_pullChain_integral {n : ℕ} (C : ChartChain U n) (f : holForms U) :
    chartChainIntegral S (subPullChain he hr C) (subRes he f) = chartChainIntegral U C f := by
  change ∑ k : Fin (n + 1), period _ _ _ = ∑ k : Fin (n + 1), period _ _ _
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [period_chart_invariant (holFormToDifferential U f) (C.index k) (e (r (C.index k)))
    (C.curve k) (C.smooth k) (sub_mapsTo_transition he hr C k)]
  apply intervalIntegral.integral_congr
  intro t ht
  obtain ⟨h1, h2⟩ := (subPullCurve_spec he hr C k).2 t ht
  change deriv (subPullCurve he hr C k) t • (holFormToDifferential S (subRes he f)).1 _ _ = _
  rw [h2]
  change _ • f.1 (e (r (C.index k))) (subPullCurve he hr C k t) = _
  rw [h1]
  rfl

/-- A chart loop of `U`, re-expressed in `S`. -/
def subPullLoop (γ : ChartLoop U) : ChartLoop S where
  len := γ.len
  chain := subPullChain he hr γ.chain
  closed := by rw [subPullChain_start, subPullChain_finish]; exact γ.closed

theorem sub_pullLoop_integral (γ : ChartLoop U) (f : holForms U) :
    chainIntegral S (subPullLoop he hr γ) (subRes he f) = chainIntegral U γ f :=
  sub_pullChain_integral he hr γ.chain f

end Pull

/-! ### Pushing chart partitions -/

variable (hinj : Function.Injective e)

/-- The functions of the pushed partition: `ρ (e i) = ρᵢ`, zero off the range of `e`. -/
def subPushFun (e : S.ι → U.ι) (P : ChartPartition S) (k : U.ι) : C(M, ℝ) := by
  classical
  exact if h : ∃ i, e i = k then P.toPartitionOfUnity h.choose else 0

include hinj in
theorem subPushFun_apply (P : ChartPartition S) (i : S.ι) :
    subPushFun e P (e i) = P.toPartitionOfUnity i := by
  classical
  have h : ∃ j, e j = e i := ⟨i, rfl⟩
  have hc : h.choose = i := hinj h.choose_spec
  unfold subPushFun
  rw [dif_pos h, hc]

theorem subPushFun_apply_of_not_mem (P : ChartPartition S) (k : U.ι) (hk : k ∉ Set.range e) :
    subPushFun e P k = 0 := by
  classical
  unfold subPushFun
  rw [dif_neg (show ¬ ∃ i, e i = k from fun h => hk h)]

include hinj in
theorem subPushFun_sum (P : ChartPartition S) (x : M) :
    ∑ᶠ k, subPushFun e P k x = ∑ᶠ i, P.toPartitionOfUnity i x := by
  classical
  letI := U.fintype
  letI := S.fintype
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  symm
  refine Fintype.sum_of_injective e hinj _ _ (fun k hk => ?_) (fun i => ?_)
  · rw [subPushFun_apply_of_not_mem he P k hk]; rfl
  · rw [subPushFun_apply he hinj]

include hinj in
/-- A chart partition of `S`, read in `U` (the charts outside `S` get the zero function). -/
def subPushPartition (P : ChartPartition S) : ChartPartition U where
  toPartitionOfUnity :=
    { toFun := subPushFun e P
      locallyFinite' := by letI := U.fintype; exact locallyFinite_of_finite _
      nonneg' := fun k x => by
        classical
        by_cases hk : k ∈ Set.range e
        · obtain ⟨i, rfl⟩ := hk
          rw [subPushFun_apply he hinj]; exact P.toPartitionOfUnity.nonneg i x
        · rw [subPushFun_apply_of_not_mem he P k hk]; exact le_refl _
      sum_eq_one' := fun x _ => by
        rw [subPushFun_sum he hinj]; exact P.toPartitionOfUnity.sum_eq_one (mem_univ x)
      sum_le_one' := fun x => by
        rw [subPushFun_sum he hinj]; exact P.toPartitionOfUnity.sum_le_one x }
  subordinate k := by
    classical
    by_cases hk : k ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hk
      change tsupport (subPushFun e P (e i)) ⊆ _
      rw [subPushFun_apply he hinj]
      change _ ⊆ (U.chart (e i)).source
      rw [← he]
      exact P.subordinate i
    · change tsupport (subPushFun e P k) ⊆ _
      rw [subPushFun_apply_of_not_mem he P k hk]
      simp

include hinj in
theorem sub_formInner_push (P : ChartPartition S) (f g : holForms U) :
    formInner U (subPushPartition he hinj P) f g = formInner S P (subRes he f) (subRes he g) := by
  classical
  letI := U.fintype
  letI := S.fintype
  unfold formInner
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  symm
  refine Fintype.sum_of_injective e hinj _ _ (fun k hk => ?_) (fun i => ?_)
  · change ∫ z in _, ((subPushFun e P k ((U.chart k).symm z) : ℝ) : ℂ) * _ * _ = 0
    simp only [subPushFun_apply_of_not_mem he P k hk, ContinuousMap.zero_apply, Complex.ofReal_zero,
      zero_mul, MeasureTheory.integral_zero]
  · change _ = ∫ z in _, ((subPushFun e P (e i) ((U.chart (e i)).symm z) : ℝ) : ℂ) * _ * _
    simp only [subRes_apply]
    rw [subPushFun_apply he hinj, he]

/-! ### Pushing symplectic markings -/

section Marking

variable [CompactSpace M] [T2Space M]
variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {r : U.ι → S.ι} (hr : ∀ k, (U.chart k).source ⊆ (S.chart (r k)).source)

include hr

/-- **A symplectic marking of the sub-atlas `S` is a symplectic marking of `U`** (pushed loops). -/
def subPushMarking (hinj : Function.Injective e) (mS : SymplecticMarking S κ) :
    SymplecticMarking U κ where
  a i := subPushEmbedded he (mS.a i)
  b i := subPushEmbedded he (mS.b i)
  holo_alt f g := mS.holo_alt (subRes he f) (subRes he g)
  inner_eq P f g := by
    obtain ⟨P₀⟩ := exists_chartPartition (S := S)
    rw [formInner_indep U P (subPushPartition he hinj P₀), sub_formInner_push he hinj]
    exact mS.inner_eq P₀ (subRes he f) (subRes he g)
  generates γ := by
    obtain ⟨p, q, h⟩ := mS.generates (subPullLoop he hr γ)
    exact ⟨p, q, fun f => by rw [← sub_pullLoop_integral he hr γ f, h]; rfl⟩

theorem subPushMarking_A (hinj : Function.Injective e) (mS : SymplecticMarking S κ) (i : κ)
    (f : holForms U) : (subPushMarking he hr hinj mS).A i f = mS.A i (subRes he f) := rfl

theorem subPushMarking_B (hinj : Function.Injective e) (mS : SymplecticMarking S κ) (i : κ)
    (f : holForms U) : (subPushMarking he hr hinj mS).B i f = mS.B i (subRes he f) := rfl

/-- The pushed marking has the same normalized period matrices. -/
theorem sub_isNormalizedPeriodMatrix_iff (hinj : Function.Injective e)
    (mS : SymplecticMarking S κ) (Ω : Matrix κ κ ℂ) :
    IsNormalizedPeriodMatrix U (subPushMarking he hr hinj mS) Ω ↔
      IsNormalizedPeriodMatrix S mS Ω := by
  constructor
  · rintro ⟨f, hA, hB⟩
    exact ⟨fun j => subRes he (f j), hA, hB⟩
  · rintro ⟨f, hA, hB⟩
    refine ⟨fun j => (subResEquiv he).symm (f j), fun i j => ?_, fun i j => ?_⟩
    · rw [subPushMarking_A, subRes_subResEquiv_symm]; exact hA i j
    · rw [subPushMarking_B, subRes_subResEquiv_symm]; exact hB i j

/-- **The pushed marking has the same period matrix.** -/
theorem sub_periodMatrix (hinj : Function.Injective e)
    (mS : SymplecticMarking S κ) :
    periodMatrix U (subPushMarking he hr hinj mS) = periodMatrix S mS := by
  classical
  by_cases h : ∃ Ω, IsNormalizedPeriodMatrix S mS Ω
  · exact FibreMarking.periodMatrix_eq_of_isNormalizedPeriodMatrix U _
      ((sub_isNormalizedPeriodMatrix_iff he hr hinj mS _).mpr (periodMatrix_spec S mS h))
  · have h' : ¬ ∃ Ω, IsNormalizedPeriodMatrix U (subPushMarking he hr hinj mS) Ω :=
      fun ⟨Ω, hΩ⟩ => h ⟨Ω, (sub_isNormalizedPeriodMatrix_iff he hr hinj mS Ω).mp hΩ⟩
    unfold periodMatrix
    rw [dif_neg h, dif_neg h']

end Marking

end ArithCoh.Jorgenson.Degeneration.PairOne
