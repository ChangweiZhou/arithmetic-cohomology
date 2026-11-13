module

public import RequestProject.Archimedean.ComplexFibreAnalyticRRConstruct

/-!
# The Mittag-Leffler function `f_c = Σ_a χ_a tail_a(c) - s/u ∈ L(D)` and `Φ(f_c) = M c`
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set Filter MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  {C : ProjectiveFlatRelativeCurve K} {σ : K →+* ℂ}
  {hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)}

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "I" => ComplexFibreLineFrameChartIndex C σ O
local notation "φ" => complexFibreLineFrameChart C σ hSmooth O
local notation "u" => complexFibreCanonicalUnitCoefficient C σ hSmooth

local instance analyticRRConstructFunctionPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable {D : ComplexFibreAnalyticDivisor C σ}
  (dat : ComplexFibreRRPointCharts C σ hSmooth D.support) (c : ComplexFibreRRIndex D → ℂ)

/-- `Σ_a χ_a tail_a(c)`, transported to the chart `j`. -/
def complexFibreRRTailSum (j : I) (z : ℂ) : ℂ :=
  ∑ a : D.support, complexFibreRRTr C σ hSmooth (dat.chart a.val) (complexFibreRRCutTail dat c a) j z

theorem complexFibreRRTailSum_transition {j k : I} {z : ℂ}
    (hz : z ∈ ((φ j).symm.trans (φ k)).source) :
    complexFibreRRTailSum dat c j z = complexFibreRRTailSum dat c k (((φ j).symm.trans (φ k)) z) :=
  Finset.sum_congr rfl fun _ _ => complexFibreRRTr_transition _ _ hz

/-- The physical images of distinct discs are disjoint, in chart coordinates. -/
theorem complexFibreRR_cutTail_other_zero {a b : D.support} (hab : b ≠ a) {w : ℂ}
    (hw : w ∈ Metric.closedBall (dat.centre a.val) (dat.rad a.val)) :
    complexFibreRRTr C σ hSmooth (dat.chart b.val) (complexFibreRRCutTail dat c b)
      (dat.chart a.val) w = 0 := by
  by_cases hs : (φ (dat.chart a.val)).symm w ∈ (φ (dat.chart b.val)).source
  · rw [complexFibreRRTr_of_mem hs]
    apply image_eq_zero_of_notMem_tsupport
    intro hm
    have hm' := (tsupport_mul_subset_left (f := ⇑(dat.cutoff b.val))).trans
      (dat.cutoff_tsupport b.val) hm
    apply dat.disj a.val a.property b.val b.property (fun h => hab (Subtype.ext h.symm)) w hw _
      (Metric.ball_subset_closedBall hm')
    exact ((φ (dat.chart b.val)).left_inv hs).symm
  · exact complexFibreRRTr_of_not_mem hs

theorem complexFibreRR_tailForm_other_zero {a b : D.support} (hab : b ≠ a) {w : ℂ}
    (hw : w ∈ Metric.closedBall (dat.centre a.val) (dat.rad a.val)) :
    complexFibreMLFormCoeff C σ hSmooth (dat.chart b.val) ((complexFibreRRTailForms dat c).coeff b)
      (dat.chart a.val) w = 0 := by
  apply complexFibreMLFormCoeff_of_not_mem
  rintro ⟨y, hy, hyw⟩
  have hy' : y ∈ Metric.ball (dat.centre b.val) (dat.rad b.val) :=
    complexFibreRR_cutoffProduct_tsupport (dat.cutoff b.val) _ hy
  exact dat.disj a.val a.property b.val b.property (fun h => hab (Subtype.ext h.symm)) w hw y
    (Metric.ball_subset_closedBall hy') hyw.symm

theorem complexFibreRRTailSum_ball {a : D.support} {w : ℂ}
    (hw : w ∈ Metric.ball (dat.centre a.val) (dat.rad a.val / 2)) :
    complexFibreRRTailSum dat c (dat.chart a.val) w = complexFibreRRTailAt dat c a w := by
  have hwc : w ∈ Metric.closedBall (dat.centre a.val) (dat.rad a.val) :=
    Metric.ball_subset_closedBall (dat.ball_half_sub _ hw)
  rw [complexFibreRRTailSum, Finset.sum_eq_single a
    (fun b _ hb => complexFibreRR_cutTail_other_zero dat c hb hwc)
    (fun h => absurd (Finset.mem_univ a) h),
    complexFibreRRTr_self (dat.ball_sub_target _ (dat.ball_half_sub _ hw)),
    complexFibreRRCutTail, (dat.cutoff_eq_one_nhds a.val
      (Metric.ball_subset_closedBall hw)).self_of_nhds, one_mul]

variable (hc : c ∈ LinearMap.ker (complexFibreRRObstruction dat))
include hc

/-- `s_{i_a}` is holomorphic on `B(z_a, R_a/2)`. -/
theorem complexFibreRRsc_analytic_ball (a : D.support) :
    AnalyticOnNhd ℂ (complexFibreRRsc dat c hc (dat.chart a.val))
      (Metric.ball (dat.centre a.val) (dat.rad a.val / 2)) := by
  intro w hw
  apply complexFibreML_analyticAt_of_localDbar
  filter_upwards [Metric.isOpen_ball.mem_nhds hw] with y hy
  have hyt := dat.ball_sub_target _ (dat.ball_half_sub _ hy)
  refine ⟨(complexFibreOriginalLineCoefficient_contDiffOn C σ hSmooth O _ _).contDiffAt
    ((φ (dat.chart a.val)).open_target.mem_nhds hyt), ?_⟩
  rw [complexFibreRRsc_localDbar dat c hc hyt]
  refine Finset.sum_eq_zero fun b _ => ?_
  by_cases hab : b = a
  · subst hab
    rw [complexFibreMLFormCoeff_self C σ hSmooth _ _ hyt]
    change localDbar (dat.cutoff b.val) y * _ = 0
    rw [(complexFibreRR_localDbar_eventually_zero (dat.cutoff b.val)
      (dat.cutoff_eq_one_nhds b.val (Metric.ball_subset_closedBall hy))).self_of_nhds, zero_mul]
  · exact complexFibreRR_tailForm_other_zero dat c hab
      (Metric.ball_subset_closedBall (dat.ball_half_sub _ hy))

open Classical in
/-- **The Mittag-Leffler function** `f_c`. -/
def complexFibreRRMLCoeff (j : I) (z : ℂ) : ℂ :=
  if z ∈ (φ j).target ∧ (φ j).symm z ∉ D.support then
    complexFibreRRTailSum dat c j z - complexFibreRRsc dat c hc j z / u j z
  else 0

theorem complexFibreRRMLCoeff_of_good {j : I} {z : ℂ} (hz : z ∈ (φ j).target)
    (hzS : (φ j).symm z ∉ D.support) :
    complexFibreRRMLCoeff dat c hc j z =
      complexFibreRRTailSum dat c j z - complexFibreRRsc dat c hc j z / u j z := by
  rw [complexFibreRRMLCoeff, if_pos ⟨hz, hzS⟩]

/-- On the punctured disc of `a`, `f_c = tail_a(c) - s/u`. -/
theorem complexFibreRRMLCoeff_ball {a : D.support} {w : ℂ}
    (hw : w ∈ Metric.ball (dat.centre a.val) (dat.rad a.val / 2)) (hwz : w ≠ dat.centre a.val) :
    complexFibreRRMLCoeff dat c hc (dat.chart a.val) w =
      complexFibreRRTailAt dat c a w -
        complexFibreRRsc dat c hc (dat.chart a.val) w / u (dat.chart a.val) w := by
  rw [complexFibreRRMLCoeff_of_good dat c hc (dat.ball_sub_target _ (dat.ball_half_sub _ hw))
    (dat.symm_not_mem_of_ball a.property (dat.ball_half_sub _ hw) hwz),
    complexFibreRRTailSum_ball dat c hw]

theorem complexFibreRRMLCoeff_transition {j k : I} {z : ℂ}
    (hz : z ∈ ((φ j).symm.trans (φ k)).source) :
    complexFibreRRMLCoeff dat c hc j z =
      complexFibreRRMLCoeff dat c hc k (((φ j).symm.trans (φ k)) z) := by
  have hkinv : (φ k).symm (((φ j).symm.trans (φ k)) z) = (φ j).symm z := (φ k).left_inv hz.2
  have hzt : z ∈ (φ j).target := hz.1
  have hTt : ((φ j).symm.trans (φ k)) z ∈ (φ k).target := (φ k).map_source hz.2
  by_cases hS : (φ j).symm z ∈ D.support
  · rw [complexFibreRRMLCoeff, complexFibreRRMLCoeff, if_neg (fun h => h.2 hS),
      if_neg (fun h => h.2 (hkinv ▸ hS))]
  · rw [complexFibreRRMLCoeff_of_good dat c hc hzt hS,
      complexFibreRRMLCoeff_of_good dat c hc hTt (by rw [hkinv]; exact hS),
      complexFibreRRTailSum_transition dat c hz]
    simp only [complexFibreRRsc]
    rw [complexFibreOriginalLineCoefficient_transition C σ hSmooth O _ j k hz,
      complexFibreCanonicalUnitCoefficient_overlap C σ hSmooth j k z hz,
      mul_div_mul_left _ _ (complexFibreLineFrameCoefficient_ne_zero C σ hSmooth O j k z hz)]

/-- Smoothness and `∂̄` of the transported tails away from `supp D`. -/
theorem complexFibreRRTr_cutTail_localDbar (a : D.support) {j : I} {w : ℂ}
    (hw : w ∈ (φ j).target) (hwS : (φ j).symm w ∉ D.support) :
    ContDiffAt ℝ ∞ (complexFibreRRTr C σ hSmooth (dat.chart a.val) (complexFibreRRCutTail dat c a) j) w ∧
    localDbar (complexFibreRRTr C σ hSmooth (dat.chart a.val) (complexFibreRRCutTail dat c a) j) w *
        u j w =
      complexFibreMLFormCoeff C σ hSmooth (dat.chart a.val) ((complexFibreRRTailForms dat c).coeff a)
        j w := by
  classical
  by_cases hs : (φ j).symm w ∈ (φ (dat.chart a.val)).source
  · have hzT : w ∈ ((φ j).symm.trans (φ (dat.chart a.val))).source := ⟨hw, hs⟩
    have hne : ((φ j).symm.trans (φ (dat.chart a.val))) w ≠ dat.centre a.val := by
      intro h
      apply hwS
      have : (φ j).symm w = a.val := (φ (dat.chart a.val)).injOn hs (dat.mem a.val) h
      rw [this]
      exact a.property
    have hT := complexFibreLineFrameChart_transition_analyticOnNhd C σ hSmooth O j _ w hzT
    refine ⟨((complexFibreRRCutTail_contDiffAt dat c a hne).comp w
      (hT.restrictScalars (𝕜 := ℝ)).contDiffAt).congr_of_eventuallyEq
        (complexFibreRRTr_eventually_comp hzT), ?_⟩
    rw [complexFibreRR_localDbar_congr (complexFibreRRTr_eventually_comp hzT)]
    have hchain := localDbar_comp_of_hasDerivAt
      ((complexFibreRRCutTail_contDiffAt dat c a hne).differentiableAt (by simp))
      (complexFibreFrameTransition_hasDerivAt C σ hSmooth O j _ hzT)
    change localDbar (complexFibreRRCutTail dat c a ∘ ((φ j).symm.trans (φ (dat.chart a.val)))) w *
      _ = _
    rw [hchain, complexFibreRRCutTail_localDbar dat c a hne, complexFibreMLFormCoeff, if_pos hs,
      complexFibreCanonicalUnitCoefficient_overlap C σ hSmooth j _ w hzT]
    have hTw : ((φ j).symm.trans (φ (dat.chart a.val))) w =
        (φ (dat.chart a.val)) ((φ j).symm w) := rfl
    simp only [complexFibreFormFrameCoefficient, complexFibreRRTailForms]
    rw [hTw]
    ring
  · have hK : (φ j).symm w ∉ (φ (dat.chart a.val)).symm '' tsupport (complexFibreRRCutTail dat c a) := by
      rintro ⟨y, hy, hyz⟩
      exact hs (hyz ▸ (φ (dat.chart a.val)).map_target (complexFibreRRCutTail_tsupport dat c a hy))
    have hev := complexFibreRRTr_eventually_zero (complexFibreRRCutTail_hasCompactSupport dat c a)
      (complexFibreRRCutTail_tsupport dat c a) hw hK
    refine ⟨contDiffAt_const.congr_of_eventuallyEq hev, ?_⟩
    rw [complexFibreRR_localDbar_eventually_zero_of_eventuallyEq hev, zero_mul,
      complexFibreMLFormCoeff, if_neg hs]

/-- **`f_c` is holomorphic away from `supp D`.** -/
theorem complexFibreRRMLCoeff_analyticAt {j : I} {z : ℂ} (hz : z ∈ (φ j).target)
    (hzS : (φ j).symm z ∉ D.support) : AnalyticAt ℂ (complexFibreRRMLCoeff dat c hc j) z := by
  let E : ℂ → ℂ := fun w => complexFibreRRTailSum dat c j w * u j w - complexFibreRRsc dat c hc j w
  have hE : AnalyticAt ℂ E z := by
    apply complexFibreML_analyticAt_of_localDbar
    filter_upwards [complexFibreRR_eventually_not_mem hz hzS] with w hw
    have hpart := fun a => complexFibreRRTr_cutTail_localDbar dat c hc a hw.1 hw.2
    have hsum : ContDiffAt ℝ ∞ (complexFibreRRTailSum dat c j) w :=
      ContDiffAt.sum fun a _ => (hpart a).1
    have hu := complexFibreCanonicalUnitCoefficient_analyticOnNhd C σ hSmooth j w hw.1
    have hsc : ContDiffAt ℝ ∞ (complexFibreRRsc dat c hc j) w :=
      (complexFibreOriginalLineCoefficient_contDiffOn C σ hSmooth O _ _).contDiffAt
        ((φ j).open_target.mem_nhds hw.1)
    refine ⟨(hsum.mul (hu.restrictScalars (𝕜 := ℝ)).contDiffAt).sub hsc, ?_⟩
    have h1 : localDbar (fun x => complexFibreRRTailSum dat c j x * u j x) w =
        localDbar (complexFibreRRTailSum dat c j) w * u j w :=
      localDbar_mul_of_hasDerivAt (hsum.differentiableAt (by simp)) hu.differentiableAt.hasDerivAt
    have h2 : localDbar (complexFibreRRTailSum dat c j) w = ∑ a : D.support,
        localDbar (complexFibreRRTr C σ hSmooth (dat.chart a.val)
          (complexFibreRRCutTail dat c a) j) w := by
      unfold localDbar complexFibreRRTailSum
      rw [fderiv_fun_sum (fun a _ => ((hpart a).1).differentiableAt (by simp)), map_sum]
    have h3 : localDbar E w = localDbar (fun x => complexFibreRRTailSum dat c j x * u j x) w -
        localDbar (complexFibreRRsc dat c hc j) w := by
      unfold localDbar
      rw [fderiv_fun_sub (((hsum.mul (hu.restrictScalars (𝕜 := ℝ)).contDiffAt)).differentiableAt
        (by simp)) (hsc.differentiableAt (by simp)), map_sub]
    rw [h3, h1, h2, complexFibreRRsc_localDbar dat c hc hw.1, Finset.sum_mul, sub_eq_zero]
    exact Finset.sum_congr rfl fun a _ => (hpart a).2
  have hu := complexFibreCanonicalUnitCoefficient_analyticOnNhd C σ hSmooth j z hz
  have hu0 := complexFibreCanonicalUnitCoefficient_ne_zero C σ hSmooth j z hz
  refine (hE.div hu hu0).congr ?_
  filter_upwards [complexFibreRR_eventually_not_mem hz hzS] with w hw
  have huw := complexFibreCanonicalUnitCoefficient_ne_zero C σ hSmooth j w hw.1
  rw [complexFibreRRMLCoeff_of_good dat c hc hw.1 hw.2]
  simp only [E, Pi.div_apply]
  field_simp

/-- Near `z_a`, `f_c = tail_a(c) - s/u` (meromorphic of order `≥ -D(a)`). -/
theorem complexFibreRRMLCoeff_order (hD : ∀ q, 0 ≤ D q) (a : D.support) :
    MeromorphicAt (complexFibreRRMLCoeff dat c hc (dat.chart a.val)) (dat.centre a.val) ∧
      ((-D a.val : ℤ) : WithTop ℤ) ≤
        meromorphicOrderAt (complexFibreRRMLCoeff dat c hc (dat.chart a.val)) (dat.centre a.val) := by
  have hcen : dat.centre a.val ∈ Metric.ball (dat.centre a.val) (dat.rad a.val / 2) :=
    Metric.mem_ball_self (by linarith [dat.rad_pos a.val])
  have hscu : AnalyticAt ℂ (fun w => complexFibreRRsc dat c hc (dat.chart a.val) w /
      u (dat.chart a.val) w) (dat.centre a.val) :=
    (complexFibreRRsc_analytic_ball dat c hc a _ hcen).div
      (complexFibreCanonicalUnitCoefficient_analyticOnNhd C σ hSmooth _ _
        (dat.centre_mem_target a.val))
      (complexFibreCanonicalUnitCoefficient_ne_zero C σ hSmooth _ _ (dat.centre_mem_target a.val))
  have heq : complexFibreRRMLCoeff dat c hc (dat.chart a.val) =ᶠ[𝓝[≠] dat.centre a.val]
      complexFibreRRTailAt dat c a + fun w => -(complexFibreRRsc dat c hc (dat.chart a.val) w /
        u (dat.chart a.val) w) := by
    filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds hcen), self_mem_nhdsWithin]
      with w hw hwz
    rw [complexFibreRRMLCoeff_ball dat c hc hw hwz]
    rfl
  have htm := complexFibreRRTail_meromorphicAt (dat.centre a.val) (D a.val).toNat
    (fun k => c ⟨a, k⟩)
  refine ⟨(htm.add hscu.neg.meromorphicAt).congr heq.symm, ?_⟩
  rw [meromorphicOrderAt_congr heq, ← complexFibreRR_toNat_eq hD]
  apply complexFibreRR_order_add htm hscu.neg.meromorphicAt
    (complexFibreRRTail_order _ _ _)
  refine le_trans ?_ hscu.neg.meromorphicOrderAt_nonneg
  exact_mod_cast (by omega : -((D a.val).toNat : ℤ) ≤ 0)

/-- **`f_c ∈ L(D)`.** -/
theorem complexFibreRRMLCoeff_mem (hD : ∀ q, 0 ≤ D q) :
    complexFibreRRMLCoeff dat c hc ∈ complexFibreAnalyticLSubmodule C σ hSmooth D := by
  refine ⟨fun j z hz hD0 => complexFibreRRMLCoeff_analyticAt dat c hc hz
    (Finsupp.notMem_support_iff.mpr hD0), fun j z hz hD0 => ?_,
    fun j k z hz => complexFibreRRMLCoeff_transition dat c hc hz, fun j z hz => ?_⟩
  · have hS : (φ j).symm z ∈ D.support := Finsupp.mem_support_iff.mpr hD0
    set a : D.support := ⟨(φ j).symm z, hS⟩
    have hzT : z ∈ ((φ j).symm.trans (φ (dat.chart a.val))).source := ⟨hz, dat.mem a.val⟩
    have htr := complexFibreRR_order_transfer (Fi := complexFibreRRMLCoeff dat c hc (dat.chart a.val))
      (Fj := complexFibreRRMLCoeff dat c hc j) (A := fun _ => 1) hzT analyticAt_const one_ne_zero
      (fun w hw => by rw [one_mul]; exact complexFibreRRMLCoeff_transition dat c hc hw)
    have hTz : ((φ j).symm.trans (φ (dat.chart a.val))) z = dat.centre a.val := rfl
    rw [hTz] at htr
    obtain ⟨hm, ho⟩ := complexFibreRRMLCoeff_order dat c hc hD a
    refine ⟨by rw [complexFibreRRMLCoeff, if_neg (fun h => h.2 hS)], htr.2.mpr hm, ?_⟩
    rw [htr.1]
    exact ho
  · rw [complexFibreRRMLCoeff, if_neg (fun h => hz h.1)]

/-- The Mittag-Leffler function as an element of `L(D)`. -/
def complexFibreRRMLFunction (hD : ∀ q, 0 ≤ D q) : complexFibreAnalyticLSubmodule C σ hSmooth D :=
  ⟨complexFibreRRMLCoeff dat c hc, complexFibreRRMLCoeff_mem dat c hc hD⟩

/-- **`Φ(f_c) = M c`.** -/
theorem complexFibreRRPrincipalMap_mlFunction (hD : ∀ q, 0 ≤ D q) :
    complexFibreRRPrincipalMap dat (complexFibreRRMLFunction dat c hc hD) =
      complexFibreRRTailMap dat c := by
  funext x
  change (∫ w, localDbar (dat.smallCutoff x.1.val) w *
      ((w - dat.centre x.1.val) ^ (x.2 : ℕ) * complexFibreRRMLCoeff dat c hc (dat.chart x.1.val) w)) =
    ∫ w, localDbar (dat.smallCutoff x.1.val) w *
      ((w - dat.centre x.1.val) ^ (x.2 : ℕ) * complexFibreRRTailAt dat c x.1 w)
  have hG : AnalyticOnNhd ℂ (fun w => (w - dat.centre x.1.val) ^ (x.2 : ℕ) *
      (complexFibreRRsc dat c hc (dat.chart x.1.val) w / u (dat.chart x.1.val) w))
      (Metric.ball (dat.centre x.1.val) (dat.rad x.1.val / 2)) := fun w hw =>
    (by fun_prop : AnalyticAt ℂ (fun w : ℂ => (w - dat.centre x.1.val) ^ (x.2 : ℕ)) w).mul
      ((complexFibreRRsc_analytic_ball dat c hc x.1 w hw).div
        (complexFibreCanonicalUnitCoefficient_analyticOnNhd C σ hSmooth _ w
          (dat.ball_sub_target _ (dat.ball_half_sub _ hw)))
        (complexFibreCanonicalUnitCoefficient_ne_zero C σ hSmooth _ w
          (dat.ball_sub_target _ (dat.ball_half_sub _ hw))))
  rw [complexFibreRR_cutoff_integrand_congr (dat.smallCutoff x.1.val)
    (dat.smallCutoff_eq_one_centre _)
    (G := fun w => (w - dat.centre x.1.val) ^ (x.2 : ℕ) * complexFibreRRTailAt dat c x.1 w -
      (w - dat.centre x.1.val) ^ (x.2 : ℕ) *
        (complexFibreRRsc dat c hc (dat.chart x.1.val) w / u (dat.chart x.1.val) w))
    (fun w hw hwz => by rw [complexFibreRRMLCoeff_ball dat c hc hw hwz]; ring)]
  have hsplit : (fun w => localDbar (dat.smallCutoff x.1.val) w *
      ((w - dat.centre x.1.val) ^ (x.2 : ℕ) * complexFibreRRTailAt dat c x.1 w -
        (w - dat.centre x.1.val) ^ (x.2 : ℕ) *
          (complexFibreRRsc dat c hc (dat.chart x.1.val) w / u (dat.chart x.1.val) w))) =
      fun w => localDbar (dat.smallCutoff x.1.val) w *
        ((w - dat.centre x.1.val) ^ (x.2 : ℕ) * complexFibreRRTailAt dat c x.1 w) -
        localDbar (dat.smallCutoff x.1.val) w * ((w - dat.centre x.1.val) ^ (x.2 : ℕ) *
          (complexFibreRRsc dat c hc (dat.chart x.1.val) w / u (dat.chart x.1.val) w)) := by
    funext w
    ring
  rw [hsplit, integral_sub
    (complexFibreRR_cutoffProduct_integrable _ (dat.smallCutoff_eq_one_centre _)
      (h := fun w => (w - dat.centre x.1.val) ^ (x.2 : ℕ) * complexFibreRRTailAt dat c x.1 w)
      (fun w _ hwz => (by fun_prop : AnalyticAt ℂ (fun w : ℂ =>
        (w - dat.centre x.1.val) ^ (x.2 : ℕ)) w).mul
        (complexFibreRRTailAt_analyticAt dat c x.1 hwz)))
    (complexFibreRR_cutoffProduct_integrable _ (dat.smallCutoff_eq_one_centre _)
      (h := fun w => (w - dat.centre x.1.val) ^ (x.2 : ℕ) *
        (complexFibreRRsc dat c hc (dat.chart x.1.val) w / u (dat.chart x.1.val) w))
      (fun w hw _ => hG w hw)),
    complexFibreRR_cutoff_integral_analytic _ hG, sub_zero]

end ArithCoh.Archimedean
