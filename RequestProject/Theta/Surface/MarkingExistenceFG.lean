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

end ArithCoh.Theta
