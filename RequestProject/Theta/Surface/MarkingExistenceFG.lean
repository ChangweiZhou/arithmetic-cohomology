module

public import RequestProject.Theta.Surface.MarkingExistenceRank

/-!
# T6 / L1, step 1: the loop-period group is finitely generated

* `ChartBall S`: a chart disc `B(c, 2r)` with `closedBall(c, 2r) ⊆ target`; `V B = chart⁻¹ B(c, r)`,
  `V' B = chart⁻¹ B(c, 2r)`, `Kb B = chart⁻¹ closedBall(c, r)` (compact).
* `segPsi B z`: the period functional of the straight chart segment `c → z` (a primitive of every
  holomorphic form on the disc, `segPsi_hasDerivAt`); `ptPsi B x = segPsi B (chart x)`.
* `transitionFun B B' x = ptPsi B x − ptPsi B' x` is locally constant on `V' B ∩ V' B'`
  (`transitionFun_eventually_eq`), hence has finite image on `Kb B ∩ Kb B'`.
-/

@[expose] public noncomputable section

open Set Complex Filter Metric
open scoped Topology
open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
  ArithCoh.Jorgenson.Degeneration.Differentials

set_option linter.unusedSectionVars false

namespace ArithCoh.Theta

universe u

variable {M : Type u} [TopologicalSpace M] {S : FiniteHolAtlas M}

variable (S) in
/-- A chart disc of radius `2r` with closure in the chart target. -/
structure ChartBall where
  i : S.ι
  c : ℂ
  r : ℝ
  hr : 0 < r
  hball : closedBall c (2 * r) ⊆ (S.chart i).target

namespace ChartBall

variable (B : ChartBall S)

/-- The small set `chart⁻¹ B(c, r)`. -/
def V : Set M := (S.chart B.i).source ∩ (S.chart B.i) ⁻¹' ball B.c B.r

/-- The big set `chart⁻¹ B(c, 2r)`. -/
def V' : Set M := (S.chart B.i).source ∩ (S.chart B.i) ⁻¹' ball B.c (2 * B.r)

/-- The compact `chart⁻¹ closedBall(c, r)`. -/
def Kb : Set M := (S.chart B.i).symm '' closedBall B.c B.r

theorem isOpen_V : IsOpen B.V :=
  (S.chart B.i).continuousOn.isOpen_inter_preimage (S.chart B.i).open_source isOpen_ball

theorem isOpen_V' : IsOpen B.V' :=
  (S.chart B.i).continuousOn.isOpen_inter_preimage (S.chart B.i).open_source isOpen_ball

theorem ball_sub : ball B.c (2 * B.r) ⊆ (S.chart B.i).target :=
  ball_subset_closedBall.trans B.hball

theorem closedBall_r_sub : closedBall B.c B.r ⊆ (S.chart B.i).target :=
  (closedBall_subset_closedBall (by linarith [B.hr])).trans B.hball

theorem isCompact_Kb : IsCompact B.Kb :=
  (isCompact_closedBall _ _).image_of_continuousOn
    ((S.chart B.i).continuousOn_symm.mono B.closedBall_r_sub)

theorem V_sub_Kb : B.V ⊆ B.Kb := fun x hx =>
  ⟨S.chart B.i x, ball_subset_closedBall hx.2, (S.chart B.i).left_inv hx.1⟩

theorem Kb_sub_V' : B.Kb ⊆ B.V' := by
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨(S.chart B.i).map_target (B.closedBall_r_sub hz), ?_⟩
  show S.chart B.i ((S.chart B.i).symm z) ∈ ball B.c (2 * B.r)
  rw [(S.chart B.i).right_inv (B.closedBall_r_sub hz)]
  exact lt_of_le_of_lt (mem_closedBall.1 hz) (by linarith [B.hr])

theorem segCurve_mapsTo {z : ℂ} (hz : z ∈ ball B.c (2 * B.r)) :
    MapsTo (segCurve B.c z) (uIcc (0 : ℝ) 1) (S.chart B.i).target :=
  (segCurve_mem_ball (mem_ball_self (by linarith [B.hr])) hz).mono_right B.ball_sub

/-- The one-segment chain `c → z`. -/
def segChain {z : ℂ} (hz : z ∈ ball B.c (2 * B.r)) : ChartChain S 0 where
  index _ := B.i
  curve _ := segCurve B.c z
  smooth _ := contDiff_segCurve _ _
  mem _ := B.segCurve_mapsTo hz
  join k := k.elim0

open scoped Classical in
/-- The period functional of the segment `c → z` (zero outside the disc). -/
def segPsi (z : ℂ) : holForms S →ₗ[ℂ] ℂ :=
  if hz : z ∈ ball B.c (2 * B.r) then chartChainIntegral S (B.segChain hz) else 0

theorem segPsi_apply {z : ℂ} (hz : z ∈ ball B.c (2 * B.r)) (f : holForms S) :
    B.segPsi z f = period (holFormToDifferential S f) B.i (segCurve B.c z) := by
  rw [segPsi, dif_pos hz]
  change ∑ k : Fin 1, _ = _
  rw [Fin.sum_univ_one]
  rfl

/-- `segPsi` is a primitive of every holomorphic form on the disc. -/
theorem segPsi_hasDerivAt (f : holForms S) {z : ℂ} (hz : z ∈ ball B.c (2 * B.r)) :
    HasDerivAt (fun w => B.segPsi w f) (f.1 B.i z) z := by
  obtain ⟨G, hG⟩ := ((f.2.1 B.i).mono B.ball_sub).isExactOn_ball
  have hc : B.c ∈ ball B.c (2 * B.r) := mem_ball_self (by linarith [B.hr])
  have heq : (fun w => B.segPsi w f) =ᶠ[𝓝 z] fun w => G w - G B.c := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    rw [segPsi_apply B hw, period]
    simp only [coefficient_holFormToDifferential]
    exact integral_segCurve_primitive (E := ℂ) (g := fun z => f.1 B.i z) hG
      ((f.2.1 B.i).continuousOn.mono B.ball_sub) hc hw
  exact ((hG z hz).sub_const _).congr_of_eventuallyEq heq

/-- The point functional `x ↦ segPsi B (chart x)`. -/
def ptPsi (x : M) : holForms S →ₗ[ℂ] ℂ := B.segPsi (S.chart B.i x)

end ChartBall

/-- The transition functional of two chart discs. -/
def transitionFun (B B' : ChartBall S) (x : M) : holForms S →ₗ[ℂ] ℂ := B.ptPsi x - B'.ptPsi x

/-- **The transition functional is locally constant** on `V' B ∩ V' B'`. -/
theorem transitionFun_eventually_eq (B B' : ChartBall S) {x : M} (hx : x ∈ B.V' ∩ B'.V') :
    ∀ᶠ y in 𝓝 x, transitionFun B B' y = transitionFun B B' x := by
  set T := transition S.chart B.i B'.i
  set z₀ := S.chart B.i x
  have hz₀T : z₀ ∈ T.source := by
    refine ⟨(S.chart B.i).map_source hx.1.1, ?_⟩
    show (S.chart B.i).symm (S.chart B.i x) ∈ (S.chart B'.i).source
    rw [(S.chart B.i).left_inv hx.1.1]
    exact hx.2.1
  have hTz₀ : T z₀ = S.chart B'.i x := by
    show S.chart B'.i ((S.chart B.i).symm (S.chart B.i x)) = _
    rw [(S.chart B.i).left_inv hx.1.1]
  -- an open set around `z₀` where both primitives are defined
  set W : Set ℂ := ball B.c (2 * B.r) ∩ (T.source ∩ T ⁻¹' ball B'.c (2 * B'.r))
  have hWo : IsOpen W := isOpen_ball.inter
    (T.continuousOn.isOpen_inter_preimage T.open_source isOpen_ball)
  have hz₀W : z₀ ∈ W := ⟨hx.1.2, hz₀T, by rw [mem_preimage, hTz₀]; exact hx.2.2⟩
  obtain ⟨ε, hε, hεW⟩ := Metric.isOpen_iff.1 hWo z₀ hz₀W
  -- the difference has zero derivative on `ball z₀ ε`
  have hconst : ∀ f : holForms S, ∀ w ∈ ball z₀ ε,
      B.segPsi w f - B'.segPsi (T w) f = B.segPsi z₀ f - B'.segPsi (T z₀) f := by
    intro f w hw
    have hT : ∀ v ∈ W, HasDerivAt T (deriv T v) v := fun v hv =>
      ((analyticOnNhd_of_mem_complexGroupoid (S.holo B.i B'.i)) v hv.2.1).differentiableAt.hasDerivAt
    have hd : ∀ v ∈ ball z₀ ε, HasDerivAt (fun w => B.segPsi w f - B'.segPsi (T w) f) 0 v := by
      intro v hv
      have hvW := hεW hv
      have h1 := B.segPsi_hasDerivAt f hvW.1
      have h2 := (B'.segPsi_hasDerivAt f hvW.2.2).comp v (hT v hvW)
      have hco : f.1 B.i v = (canonicalCocycle S).coeff B.i B'.i v * f.1 B'.i (T v) :=
        f.2.2.2 B.i B'.i v hvW.2.1
      rw [canonicalCocycle_coeff_of_mem S hvW.2.1] at hco
      convert h1.sub h2 using 1
      rw [hco]
      ring
    have := (convex_ball z₀ ε).is_const_of_fderivWithin_eq_zero (𝕜 := ℂ)
      (f := fun w => B.segPsi w f - B'.segPsi (T w) f)
      (fun v hv => (hd v hv).differentiableAt.differentiableWithinAt)
      (fun v hv => by
        rw [fderivWithin_of_isOpen isOpen_ball hv, (hd v hv).hasFDerivAt.fderiv]
        ext; simp)
      hw (mem_ball_self hε)
    exact this
  -- transport to `M`
  have hnb : (S.chart B.i).source ∩ (S.chart B.i) ⁻¹' ball z₀ ε ∈ 𝓝 x :=
    ((S.chart B.i).continuousOn.isOpen_inter_preimage (S.chart B.i).open_source
      isOpen_ball).mem_nhds ⟨hx.1.1, mem_ball_self hε⟩
  filter_upwards [hnb] with y hy
  have hyW := hεW hy.2
  have hTy : T (S.chart B.i y) = S.chart B'.i y := by
    show S.chart B'.i ((S.chart B.i).symm (S.chart B.i y)) = _
    rw [(S.chart B.i).left_inv hy.1]
  refine LinearMap.ext fun f => ?_
  have := hconst f _ hy.2
  rw [hTy, hTz₀] at this
  simpa [transitionFun, ChartBall.ptPsi] using this

/-- A function that is locally constant on an open neighbourhood of a compact set has finite
image on it. -/
theorem finite_image_of_eventually_const {X Y : Type*} [TopologicalSpace X] {K W : Set X}
    (hK : IsCompact K) (hKW : K ⊆ W) (g : X → Y)
    (hg : ∀ x ∈ W, ∀ᶠ y in 𝓝 x, g y = g x) : (g '' K).Finite := by
  obtain ⟨t, -, ht⟩ := hK.elim_nhds_subcover (fun x => {y | g y = g x})
    (fun x hx => hg x (hKW hx))
  refine (t.finite_toSet.image g).subset ?_
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (ht hy)
  exact ⟨x, hx, hyx.symm⟩

theorem transitionFun_finite [T2Space M] (B B' : ChartBall S) :
    (transitionFun B B' '' (B.Kb ∩ B'.Kb)).Finite :=
  finite_image_of_eventually_const (B.isCompact_Kb.inter_right B'.isCompact_Kb.isClosed)
    (inter_subset_inter B.Kb_sub_V' B'.Kb_sub_V') _ fun x hx => transitionFun_eventually_eq B B' hx

/-! ### A finite cover and the finite transition set -/

theorem exists_chartBall (x : M) : ∃ B : ChartBall S, x ∈ B.V := by
  obtain ⟨i, hi⟩ := S.cover x
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (S.chart i).open_target _ ((S.chart i).map_source hi)
  refine ⟨⟨i, S.chart i x, ε / 4, by positivity, ?_⟩, hi, mem_ball_self (by positivity)⟩
  exact (closedBall_subset_ball (by linarith)).trans hball

open scoped Classical in
theorem exists_finite_cover [CompactSpace M] :
    ∃ t : Finset (ChartBall S), ∀ x : M, ∃ B ∈ t, x ∈ B.V := by
  choose Bx hBx using exists_chartBall (S := S)
  obtain ⟨t', -, ht'⟩ := isCompact_univ.elim_nhds_subcover (fun x => (Bx x).V)
    (fun x _ => (Bx x).isOpen_V.mem_nhds (hBx x))
  refine ⟨t'.image Bx, fun x => ?_⟩
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht' (mem_univ x))
  exact ⟨Bx y, Finset.mem_image_of_mem _ hy, hxy⟩

/-- The finite set of transition values of a cover. -/
def transitionSet (t : Finset (ChartBall S)) : Set (holForms S →ₗ[ℂ] ℂ) :=
  ⋃ B ∈ t, ⋃ B' ∈ t, transitionFun B B' '' (B.Kb ∩ B'.Kb)

theorem transitionSet_finite [T2Space M] (t : Finset (ChartBall S)) :
    (transitionSet t).Finite :=
  t.finite_toSet.biUnion fun B _ => t.finite_toSet.biUnion fun B' _ => transitionFun_finite B B'

/-- The group generated by the transition values. -/
def transitionGroup (t : Finset (ChartBall S)) : AddSubgroup (holForms S →ₗ[ℂ] ℂ) :=
  AddSubgroup.closure (transitionSet t)

theorem transitionFun_mem {t : Finset (ChartBall S)} {B B' : ChartBall S} (hB : B ∈ t)
    (hB' : B' ∈ t) {x : M} (hx : x ∈ B.V) (hx' : x ∈ B'.V) :
    transitionFun B B' x ∈ transitionGroup t :=
  AddSubgroup.subset_closure (mem_iUnion₂.2 ⟨B, hB, mem_iUnion₂.2 ⟨B', hB',
    ⟨x, ⟨B.V_sub_Kb hx, B'.V_sub_Kb hx'⟩, rfl⟩⟩⟩)

/-! ### One chart segment -/

section Segment

variable (i : S.ι) (γ : ℝ → ℂ) (hγ : ContDiff ℝ 1 γ)
  (hmem : MapsTo γ (uIcc (0 : ℝ) 1) (S.chart i).target)

/-- The integral of `f` along `γ|[a, b]`. -/
def segIntegral (a b : ℝ) (f : holForms S) : ℂ :=
  ∫ s in a..b, deriv γ s • f.1 i (γ s)

include hγ hmem in
theorem segIntegral_integrable (f : holForms S) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun s => deriv γ s • f.1 i (γ s)) MeasureTheory.volume a b := by
  refine ContinuousOn.intervalIntegrable ?_
  have hsub : uIcc a b ⊆ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le zero_le_one]
    exact uIcc_subset_Icc ha hb
  exact (((hγ.continuous_deriv le_rfl).continuousOn).smul
    ((f.2.1 i).continuousOn.comp hγ.continuous.continuousOn hmem)).mono hsub

include hγ hmem in
/-- **Short pieces**: if `γ|[a,b]` stays in `V B₀`, its integral is a difference of `ptPsi B₀`. -/
theorem segIntegral_short (B₀ : ChartBall S) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) (hin : ∀ s ∈ uIcc a b, (S.chart i).symm (γ s) ∈ B₀.V)
    (f : holForms S) :
    segIntegral i γ a b f =
      B₀.ptPsi ((S.chart i).symm (γ b)) f - B₀.ptPsi ((S.chart i).symm (γ a)) f := by
  have hsub : uIcc a b ⊆ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le zero_le_one]
    exact uIcc_subset_Icc ha hb
  set T := transition S.chart i B₀.i
  have hder : ∀ s ∈ uIcc a b, HasDerivAt (fun s => B₀.ptPsi ((S.chart i).symm (γ s)) f)
      (deriv γ s • f.1 i (γ s)) s := by
    intro s hs
    have hγs : γ s ∈ (S.chart i).target := hmem (hsub hs)
    have hTs : γ s ∈ T.source := ⟨hγs, (hin s hs).1⟩
    have hball : T (γ s) ∈ ball B₀.c (2 * B₀.r) :=
      ball_subset_ball (by linarith [B₀.hr]) (hin s hs).2
    have hT : HasDerivAt T (deriv T (γ s)) (γ s) :=
      ((analyticOnNhd_of_mem_complexGroupoid (S.holo i B₀.i)) _ hTs).differentiableAt.hasDerivAt
    have h := ((B₀.segPsi_hasDerivAt f hball).comp (γ s) hT).comp s
      ((hγ.differentiable one_ne_zero s).hasDerivAt)
    have hco : f.1 i (γ s) = (canonicalCocycle S).coeff i B₀.i (γ s) * f.1 B₀.i (T (γ s)) :=
      f.2.2.2 i B₀.i (γ s) hTs
    rw [canonicalCocycle_coeff_of_mem S hTs] at hco
    convert h using 1
    rw [hco, smul_eq_mul]
    ring
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hder
    (segIntegral_integrable i γ hγ hmem f ha hb)

variable (t : Finset (ChartBall S))

/-- The segment claim on `[a, b]`. -/
def SegClaim (a b : ℝ) : Prop :=
  ∀ B ∈ t, ∀ B' ∈ t, (S.chart i).symm (γ a) ∈ B.V → (S.chart i).symm (γ b) ∈ B'.V →
    ∃ g ∈ transitionGroup t, ∀ f, segIntegral i γ a b f =
      (B'.ptPsi ((S.chart i).symm (γ b)) - B.ptPsi ((S.chart i).symm (γ a)) + g) f

include hγ hmem in
theorem segClaim_short (B₀ : ChartBall S) (hB₀ : B₀ ∈ t) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) (hin : ∀ s ∈ uIcc a b, (S.chart i).symm (γ s) ∈ B₀.V) :
    SegClaim i γ t a b := by
  intro B hB B' hB' hBa hB'b
  refine ⟨transitionFun B₀ B' ((S.chart i).symm (γ b)) - transitionFun B₀ B ((S.chart i).symm (γ a)),
    sub_mem (transitionFun_mem hB₀ hB' (hin b right_mem_uIcc) hB'b)
      (transitionFun_mem hB₀ hB (hin a left_mem_uIcc) hBa), fun f => ?_⟩
  rw [segIntegral_short i γ hγ hmem B₀ ha hb hin f]
  simp only [transitionFun, LinearMap.add_apply, LinearMap.sub_apply]
  ring

include hγ hmem in
theorem segClaim_trans (hcov : ∀ x : M, ∃ B ∈ t, x ∈ B.V) {a m b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hm : m ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (h1 : SegClaim i γ t a m) (h2 : SegClaim i γ t m b) : SegClaim i γ t a b := by
  intro B hB B' hB' hBa hB'b
  obtain ⟨B'', hB'', hm''⟩ := hcov ((S.chart i).symm (γ m))
  obtain ⟨g₁, hg₁, e₁⟩ := h1 B hB B'' hB'' hBa hm''
  obtain ⟨g₂, hg₂, e₂⟩ := h2 B'' hB'' B' hB' hm'' hB'b
  refine ⟨g₁ + g₂, add_mem hg₁ hg₂, fun f => ?_⟩
  have hadd : segIntegral i γ a b f = segIntegral i γ a m f + segIntegral i γ m b f :=
    (intervalIntegral.integral_add_adjacent_intervals
      (segIntegral_integrable i γ hγ hmem f ha hm) (segIntegral_integrable i γ hγ hmem f hm hb)).symm
  rw [hadd, e₁, e₂]
  simp only [LinearMap.add_apply, LinearMap.sub_apply]
  ring

include hγ hmem in
/-- **The segment claim on `[0, 1]`** (Lebesgue subdivision). -/
theorem segClaim_unit (hcov : ∀ x : M, ∃ B ∈ t, x ∈ B.V) : SegClaim i γ t 0 1 := by
  -- the open cover of `[0, 1]`
  set O : {B // B ∈ t} → Set ℝ := fun B =>
    γ ⁻¹' ((S.chart i).target ∩ (S.chart i).symm ⁻¹' B.1.V)
  have hO : ∀ B, IsOpen (O B) := fun B => ((S.chart i).continuousOn_symm.isOpen_inter_preimage
    (S.chart i).open_target B.1.isOpen_V).preimage hγ.continuous
  have hcovI : Icc (0 : ℝ) 1 ⊆ ⋃ B, O B := by
    intro s hs
    have hγs : γ s ∈ (S.chart i).target := hmem (by rwa [uIcc_of_le zero_le_one])
    obtain ⟨B, hB, hx⟩ := hcov ((S.chart i).symm (γ s))
    exact mem_iUnion.2 ⟨⟨B, hB⟩, hγs, hx⟩
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_Icc hO hcovI
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  have hN1 : (0 : ℝ) < N + 1 := by positivity
  have hmemI : ∀ k : ℕ, k ≤ N + 1 → (k : ℝ) / (N + 1) ∈ Icc (0 : ℝ) 1 := fun k hk =>
    ⟨by positivity, (div_le_one hN1).2 (by exact_mod_cast hk)⟩
  have key : ∀ k : ℕ, k ≤ N + 1 → SegClaim i γ t 0 ((k : ℝ) / (N + 1)) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [Nat.cast_zero, zero_div]
      intro B hB B' hB' hBa hB'b
      refine ⟨transitionFun B B' ((S.chart i).symm (γ 0)),
        transitionFun_mem hB hB' hBa hB'b, fun f => ?_⟩
      simp [segIntegral, transitionFun]
    | succ k ih =>
      intro hk
      have hk' : k ≤ N + 1 := by omega
      refine segClaim_trans i γ hγ hmem t hcov ⟨le_rfl, zero_le_one⟩ (hmemI k hk') (hmemI _ hk)
        (ih hk') ?_
      obtain ⟨B₀, hB₀⟩ := hleb _ (hmemI k hk')
      refine segClaim_short i γ hγ hmem t B₀.1 B₀.2 (hmemI k hk') (hmemI _ hk) fun s hs => ?_
      have hs' : s ∈ ball ((k : ℝ) / (N + 1)) δ := by
        rw [uIcc_of_le (by gcongr; linarith)] at hs
        rw [mem_ball, Real.dist_eq, abs_lt]
        have h1 : ((k + 1 : ℕ) : ℝ) / (N + 1) - (k : ℝ) / (N + 1) = 1 / (N + 1) := by
          push_cast; ring
        have h2 : (1 : ℝ) / (N + 1) < δ :=
          lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by linarith)) hN
        constructor <;> linarith [hs.1, hs.2]
      exact (hB₀ hs').2
  have := key (N + 1) le_rfl
  rwa [Nat.cast_add, Nat.cast_one, div_self hN1.ne'] at this

end Segment

/-! ### Loops and finite generation -/

theorem chainIntegral_mem_transitionGroup [CompactSpace M] {t : Finset (ChartBall S)}
    (hcov : ∀ x : M, ∃ B ∈ t, x ∈ B.V) (γ : ChartLoop S) :
    chainIntegral S γ ∈ transitionGroup t := by
  choose Bs hBs hxBs using hcov
  set C := γ.chain
  have hseg : ∀ k, ∃ g ∈ transitionGroup t, ∀ f,
      segIntegral (C.index k) (C.curve k) 0 1 f =
        ((Bs ((S.chart (C.index k)).symm (C.curve k 1))).ptPsi
            ((S.chart (C.index k)).symm (C.curve k 1)) -
          (Bs ((S.chart (C.index k)).symm (C.curve k 0))).ptPsi
            ((S.chart (C.index k)).symm (C.curve k 0)) + g) f := fun k =>
    segClaim_unit (C.index k) (C.curve k) (C.smooth k) (C.mem k) t
      (fun x => ⟨Bs x, hBs x, hxBs x⟩) _
      (hBs _) _ (hBs _) (hxBs _) (hxBs _)
  choose g hg hgeq using hseg
  set A : M → (holForms S →ₗ[ℂ] ℂ) := fun x => (Bs x).ptPsi x
  have hsum : chainIntegral S γ = ∑ k, g k := by
    refine LinearMap.ext fun f => ?_
    rw [chainIntegral_apply, ChartChain.integral]
    have h1 : ∀ k, period (holFormToDifferential S f) (C.index k) (C.curve k) =
        A ((S.chart (C.index k)).symm (C.curve k 1)) f -
          A ((S.chart (C.index k)).symm (C.curve k 0)) f + g k f := fun k => by
      rw [period]
      simp only [coefficient_holFormToDifferential]
      have := hgeq k f
      simp only [segIntegral, LinearMap.add_apply, LinearMap.sub_apply] at this
      exact this
    simp only [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, LinearMap.coe_sum,
      Finset.sum_apply]
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ (f := fun k =>
      A ((S.chart (C.index k)).symm (C.curve k 0)) f)]
    have hjoin : ∀ k : Fin γ.len,
        A ((S.chart (C.index k.castSucc)).symm (C.curve k.castSucc 1)) f =
        A ((S.chart (C.index k.succ)).symm (C.curve k.succ 0)) f := fun k => by
      rw [C.join k]
    have hclosed : A ((S.chart (C.index (Fin.last γ.len))).symm (C.curve (Fin.last γ.len) 1)) f =
        A ((S.chart (C.index 0)).symm (C.curve 0 0)) f := by
      have := γ.closed
      unfold ChartChain.finish ChartChain.start at this
      rw [this]
    simp only [hjoin, hclosed]
    ring
  rw [hsum]
  exact sum_mem fun k _ => hg k

/-- **Step 1: the loop-period group is finitely generated** (compact Hausdorff surface). -/
theorem loopPeriodsFG [CompactSpace M] [T2Space M] : LoopPeriodsFG S := by
  obtain ⟨t, hcov⟩ := exists_finite_cover (S := S)
  have hle : loopPeriods S ≤ transitionGroup t :=
    (AddSubgroup.closure_le _).2 fun _ ⟨γ, hγ⟩ => hγ ▸ chainIntegral_mem_transitionGroup hcov γ
  have hGfg : (transitionGroup t).FG :=
    ⟨(transitionSet_finite t).toFinset, by rw [Finite.coe_toFinset]; rfl⟩
  haveI : Module.Finite ℤ (transitionGroup t) :=
    Module.Finite.iff_addGroup_fg.2 ((AddGroup.fg_iff_addSubgroup_fg _).2 hGfg)
  haveI : Module.Finite ℤ (loopPeriods S) :=
    Module.Finite.of_injective (AddSubgroup.inclusion hle).toIntLinearMap
      (AddSubgroup.inclusion_injective hle)
  exact (AddGroup.fg_iff_addSubgroup_fg _).1 (Module.Finite.iff_addGroup_fg.1 inferInstance)

end ArithCoh.Theta
