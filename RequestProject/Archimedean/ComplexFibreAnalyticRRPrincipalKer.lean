module

public import RequestProject.Archimedean.ComplexFibreAnalyticRRPrincipal

/-!
# Kernel of `Φ`, injectivity of `M`, the residue relation for principal parts

For an effective divisor `D` (`hD : ∀ q, 0 ≤ D q`) with point charts on `supp D`:

* `complexFibreRROneOff D hD ∈ L(D)`: the constant `1` (normalised to `0` on `supp D`);
* `complexFibreRRPrincipalMap_ker` (**Liouville + local residues**): on a connected `X_σ`,
  `Φ f = 0` forces `f = c · 1`;
* `complexFibreRRTailMap_injective`: `M` is injective (uniqueness of principal parts);
* `complexFibreRRPrincipalMap_mem` (**residue theorem**): every `Φ f` is `M c` with
  `c ∈ ker Ob`.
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
local notation "Forms" => ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth

local instance analyticRRPrincipalKerPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable {D : ComplexFibreAnalyticDivisor C σ}

theorem complexFibreRR_toNat_eq {D : ComplexFibreAnalyticDivisor C σ} (hD : ∀ q, 0 ≤ D q)
    (q : ComplexRationalPoint C σ) : ((D q).toNat : ℤ) = D q := Int.toNat_of_nonneg (hD q)

/-! ### The constant function in `L(D)` -/

variable (hSmooth) in
open Classical in
/-- The constant `1`, normalised to `0` on `supp D`. -/
def complexFibreRROneOff (D : ComplexFibreAnalyticDivisor C σ) (hD : ∀ q, 0 ≤ D q) :
    complexFibreAnalyticLSubmodule C σ hSmooth D := by
  refine ⟨fun j z => if z ∈ (φ j).target ∧ (φ j).symm z ∉ D.support then 1 else 0,
    ?_, ?_, ?_, ?_⟩
  · intro j z hz hD0
    have hzS : (φ j).symm z ∉ D.support := Finsupp.notMem_support_iff.mpr hD0
    refine (analyticAt_const (v := (1 : ℂ))).congr ?_
    filter_upwards [complexFibreRR_eventually_not_mem hz hzS] with w hw
    rw [if_pos hw]
  · intro j z hz hD0
    have hzS : (φ j).symm z ∈ D.support := Finsupp.mem_support_iff.mpr hD0
    have hev : (fun w => if w ∈ (φ j).target ∧ (φ j).symm w ∉ D.support then (1 : ℂ) else 0)
        =ᶠ[𝓝[≠] z] fun _ => (1 : ℂ) := by
      filter_upwards [complexFibreRR_eventually_ne_not_mem (S := D.support) hz] with w hw
      rw [if_pos hw]
    dsimp only
    refine ⟨by rw [if_neg (fun h => h.2 hzS)], analyticAt_const.meromorphicAt.congr hev.symm, ?_⟩
    rw [meromorphicOrderAt_congr hev]
    refine le_trans ?_ (analyticAt_const (v := (1 : ℂ))).meromorphicOrderAt_nonneg
    exact_mod_cast (by linarith [hD ((φ j).symm z)] : -D ((φ j).symm z) ≤ 0)
  · intro j k z hz
    have hkinv : (φ k).symm (((φ j).symm.trans (φ k)) z) = (φ j).symm z := (φ k).left_inv hz.2
    have hzt : z ∈ (φ j).target := hz.1
    have hTt : ((φ j).symm.trans (φ k)) z ∈ (φ k).target := (φ k).map_source hz.2
    dsimp only
    by_cases hS : (φ j).symm z ∈ D.support
    · rw [if_neg (fun h => h.2 hS), if_neg (fun h => h.2 (hkinv ▸ hS))]
    · rw [if_pos ⟨hzt, hS⟩, if_pos ⟨hTt, by rw [hkinv]; exact hS⟩]
  · intro j z hz
    dsimp only
    rw [if_neg (fun h => hz h.1)]

theorem complexFibreRROneOff_apply (hD : ∀ q, 0 ≤ D q) {j : I} {z : ℂ}
    (hz : z ∈ (φ j).target) (hzS : (φ j).symm z ∉ D.support) :
    (complexFibreRROneOff hSmooth D hD).val j z = 1 := by
  classical
  change (if z ∈ (φ j).target ∧ (φ j).symm z ∉ D.support then (1 : ℂ) else 0) = 1
  rw [if_pos ⟨hz, hzS⟩]

theorem complexFibreRROneOff_ne_zero [Nonempty (ComplexRationalPoint C σ)] (hD : ∀ q, 0 ≤ D q) :
    complexFibreRROneOff hSmooth D hD ≠ 0 := by
  intro h
  obtain ⟨j, -, hj⟩ := (complexFibreCanonicalUnitPartition C σ hSmooth).cover
    (Classical.arbitrary (ComplexRationalPoint C σ))
  obtain ⟨w, hw⟩ := (complexFibreRR_eventually_ne_not_mem (S := D.support)
    ((φ j).map_source hj)).exists
  have h1 := complexFibreRROneOff_apply hD hw.1 hw.2
  rw [h] at h1
  exact zero_ne_one h1

/-! ### The kernel of `Φ` -/

variable (dat : ComplexFibreRRPointCharts C σ hSmooth D.support)

theorem complexFibreRR_order_bound (hD : ∀ q, 0 ≤ D q)
    (f : complexFibreAnalyticLSubmodule C σ hSmooth D) (a : D.support) :
    MeromorphicAt (f.val (dat.chart a.val)) (dat.centre a.val) ∧
      ((-((D a.val).toNat : ℤ) : ℤ) : WithTop ℤ) ≤
        meromorphicOrderAt (f.val (dat.chart a.val)) (dat.centre a.val) := by
  have hDa : D ((φ (dat.chart a.val)).symm (dat.centre a.val)) ≠ 0 := by
    rw [ComplexFibreRRPointCharts.centre, (φ (dat.chart a.val)).left_inv (dat.mem a.val)]
    exact Finsupp.mem_support_iff.mp a.property
  obtain ⟨-, hm, ho⟩ := f.property.2.1 _ _ (dat.centre_mem_target a.val) hDa
  refine ⟨hm, ?_⟩
  rw [complexFibreRR_toNat_eq hD]
  rwa [ComplexFibreRRPointCharts.centre, (φ (dat.chart a.val)).left_inv (dat.mem a.val)] at ho

/-- If `Φ f = 0`, each chart coefficient has a removable singularity at its point. -/
theorem complexFibreRR_removable_of_principal_zero (hD : ∀ q, 0 ≤ D q)
    (f : complexFibreAnalyticLSubmodule C σ hSmooth D)
    (hf : complexFibreRRPrincipalMap dat f = 0) (a : D.support) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (Metric.ball (dat.centre a.val) (dat.rad a.val / 2)) ∧
      ∀ w ∈ Metric.ball (dat.centre a.val) (dat.rad a.val / 2), w ≠ dat.centre a.val →
        G w = f.val (dat.chart a.val) w := by
  obtain ⟨hm, ho⟩ := complexFibreRR_order_bound dat hD f a
  have hanal : ∀ w ∈ Metric.ball (dat.centre a.val) (dat.rad a.val / 2), w ≠ dat.centre a.val →
      AnalyticAt ℂ (f.val (dat.chart a.val)) w := fun w hw hwz =>
    dat.L_analytic_ball f a.property (dat.ball_half_sub _ hw) hwz
  have ho' := complexFibreRR_order_nonneg_of_integrals (dat.smallCutoff a.val)
    (Metric.mem_ball_self (by linarith [dat.rad_pos a.val]))
    (dat.smallCutoff_eq_one_centre a.val) hanal hm _ ho (fun n hn => by
      have := congrFun hf ⟨a, ⟨n, hn⟩⟩
      exact this)
  exact complexFibreRR_removable Metric.isOpen_ball
    (Metric.mem_ball_self (by linarith [dat.rad_pos a.val])) hanal hm ho'

open Classical in
/-- **The kernel of `Φ` is the constants.** -/
theorem complexFibreRRPrincipalMap_ker [ConnectedSpace (ComplexRationalPoint C σ)]
    (hD : ∀ q, 0 ≤ D q) (f : complexFibreAnalyticLSubmodule C σ hSmooth D)
    (hf : complexFibreRRPrincipalMap dat f = 0) :
    ∃ c : ℂ, f = c • complexFibreRROneOff hSmooth D hD := by
  choose G hG hGf using complexFibreRR_removable_of_principal_zero dat hD f hf
  let val : ComplexRationalPoint C σ → ℂ := fun q =>
    if h : q ∈ D.support then G ⟨q, h⟩ (dat.centre q) else 0
  let F : I → ℂ → ℂ := fun j z =>
    if z ∈ (φ j).target ∧ (φ j).symm z ∈ D.support then val ((φ j).symm z) else f.val j z
  have hF0 : F ∈ complexFibreAnalyticLSubmodule C σ hSmooth 0 := by
    refine ⟨fun j z hz _ => ?_, fun _ _ _ h => absurd rfl h, fun j k z hz => ?_,
      fun j z hz => ?_⟩
    · by_cases hS : (φ j).symm z ∈ D.support
      · set a : D.support := ⟨(φ j).symm z, hS⟩
        set T := (φ j).symm.trans (φ (dat.chart a.val))
        have hzT : z ∈ T.source := ⟨hz, dat.mem a.val⟩
        have hTz : T z = dat.centre a.val := rfl
        have hcT : Tendsto T (𝓝 z) (𝓝 (dat.centre a.val)) := by
          have := T.continuousAt hzT
          rwa [ContinuousAt, hTz] at this
        have hcen : dat.centre a.val ∈ Metric.ball (dat.centre a.val) (dat.rad a.val / 2) :=
          Metric.mem_ball_self (by linarith [dat.rad_pos a.val])
        have hGT : AnalyticAt ℂ (fun w => G a (T w)) z :=
          AnalyticAt.comp (f := ⇑T) (hTz ▸ hG a _ hcen)
            (complexFibreLineFrameChart_transition_analyticOnNhd C σ hSmooth O j _ z hzT)
        refine hGT.congr ?_
        filter_upwards [T.open_source.mem_nhds hzT,
          hcT.eventually (Metric.isOpen_ball.mem_nhds hcen),
          eventually_nhdsWithin_iff.mp (complexFibreRR_eventually_ne_not_mem (S := D.support) hz)]
          with w hw hwB hwS
        by_cases hwz : w = z
        · subst hwz
          change G a (T w) = if w ∈ (φ j).target ∧ (φ j).symm w ∈ D.support then val _ else _
          rw [if_pos ⟨hz, hS⟩, hTz]
          simp only [val, dif_pos hS]
          rfl
        · have hwS' := hwS hwz
          change G a (T w) = if w ∈ (φ j).target ∧ (φ j).symm w ∈ D.support then val _ else _
          rw [if_neg (fun h => hwS'.2 h.2), f.property.2.2.1 j _ w hw]
          have hTw : T w ≠ dat.centre a.val := by
            intro h
            apply hwS'.2
            have : (φ j).symm w = (φ j).symm z :=
              (φ (dat.chart a.val)).injOn hw.2 (dat.mem a.val) h
            rw [this]
            exact hS
          exact hGf a (T w) hwB hTw
      · have hfa := f.property.1 j z hz (Finsupp.notMem_support_iff.mp hS)
        refine hfa.congr ?_
        filter_upwards [complexFibreRR_eventually_not_mem hz hS] with w hw
        change f.val j w = if w ∈ (φ j).target ∧ (φ j).symm w ∈ D.support then _ else _
        rw [if_neg (fun h => hw.2 h.2)]
    · have hkinv : (φ k).symm (((φ j).symm.trans (φ k)) z) = (φ j).symm z :=
        (φ k).left_inv hz.2
      have hzt : z ∈ (φ j).target := hz.1
      have hTt : ((φ j).symm.trans (φ k)) z ∈ (φ k).target := (φ k).map_source hz.2
      change (if z ∈ (φ j).target ∧ (φ j).symm z ∈ D.support then val _ else f.val j z) =
        if ((φ j).symm.trans (φ k)) z ∈ (φ k).target ∧
          (φ k).symm (((φ j).symm.trans (φ k)) z) ∈ D.support then val _ else f.val k _
      by_cases hS : (φ j).symm z ∈ D.support
      · rw [if_pos ⟨hzt, hS⟩, if_pos ⟨hTt, by rw [hkinv]; exact hS⟩, hkinv]
      · rw [if_neg (fun h => hS h.2), if_neg (fun h => hS (hkinv ▸ h.2)),
          f.property.2.2.1 j k z hz]
    · change (if z ∈ (φ j).target ∧ (φ j).symm z ∈ D.support then val _ else f.val j z) = 0
      rw [if_neg (fun h => hz h.1), f.property.2.2.2 j z hz]
  obtain ⟨c, hc⟩ := complexFibreAnalyticL_zero_eq_const C σ hSmooth ⟨F, hF0⟩
  refine ⟨c, Subtype.ext (funext fun j => funext fun z => ?_)⟩
  have hcz := congrFun (congrFun (congrArg Subtype.val hc) j) z
  change F j z = (if z ∈ (φ j).target then c else 0) at hcz
  change f.val j z = c * (complexFibreRROneOff hSmooth D hD).val j z
  by_cases hz : z ∈ (φ j).target
  · by_cases hS : (φ j).symm z ∈ D.support
    · have hD0 := Finsupp.mem_support_iff.mp hS
      rw [(f.property.2.1 j z hz hD0).1]
      change (0 : ℂ) = c * (if z ∈ (φ j).target ∧ (φ j).symm z ∉ D.support then 1 else 0)
      rw [if_neg (fun h => h.2 hS), mul_zero]
    · rw [if_pos hz] at hcz
      rw [complexFibreRROneOff_apply hD hz hS, mul_one, ← hcz]
      change f.val j z = if z ∈ (φ j).target ∧ (φ j).symm z ∈ D.support then _ else _
      rw [if_neg (fun h => hS h.2)]
  · rw [f.property.2.2.2 j z hz, (complexFibreRROneOff hSmooth D hD).property.2.2.2 j z hz,
      mul_zero]

theorem complexFibreRRPrincipalMap_oneOff (hD : ∀ q, 0 ≤ D q) :
    complexFibreRRPrincipalMap dat (complexFibreRROneOff hSmooth D hD) = 0 := by
  funext x
  change (∫ w, localDbar (dat.smallCutoff x.1.val) w *
    ((w - dat.centre x.1.val) ^ (x.2 : ℕ) *
      (complexFibreRROneOff hSmooth D hD).val (dat.chart x.1.val) w)) = 0
  rw [complexFibreRR_cutoff_integrand_congr (dat.smallCutoff x.1.val)
    (dat.smallCutoff_eq_one_centre _) (G := fun w => (w - dat.centre x.1.val) ^ (x.2 : ℕ))
    (fun w hw hwz => by
      rw [complexFibreRROneOff_apply hD (dat.ball_sub_target _ (dat.ball_half_sub _ hw))
        (dat.symm_not_mem_of_ball x.1.property (dat.ball_half_sub _ hw) hwz), mul_one])]
  exact complexFibreRR_cutoff_integral_analytic _ (fun w _ => by fun_prop)

/-! ### Injectivity of `M` -/

theorem complexFibreRRTailMap_injective (hD : ∀ q, 0 ≤ D q) :
    Function.Injective (complexFibreRRTailMap dat) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro c hc
  funext x
  obtain ⟨a, k⟩ := x
  have hord := complexFibreRR_order_nonneg_of_integrals (dat.smallCutoff a.val)
    (Metric.mem_ball_self (by linarith [dat.rad_pos a.val])) (dat.smallCutoff_eq_one_centre a.val)
    (F := complexFibreRRTailAt dat c a) (fun w _ hwz => complexFibreRRTailAt_analyticAt dat c a hwz)
    (complexFibreRRTail_meromorphicAt _ _ _) _ (complexFibreRRTail_order _ _ _)
    (fun n hn => congrFun hc ⟨a, ⟨n, hn⟩⟩)
  have := complexFibreRRTail_eq_zero_of_order_nonneg (dat.centre a.val) _ _ hord
  exact congrFun this k

/-! ### Principal parts and the residue relation -/

/-- **Every `Φ f` is `M c` for an obstruction-free `c`** (the residue theorem). -/
theorem complexFibreRRPrincipalMap_mem (hD : ∀ q, 0 ≤ D q)
    (f : complexFibreAnalyticLSubmodule C σ hSmooth D) :
    ∃ c ∈ LinearMap.ker (complexFibreRRObstruction dat),
      complexFibreRRPrincipalMap dat f = complexFibreRRTailMap dat c := by
  have hpp : ∀ a : D.support, ∃ c : Fin (D a.val).toNat → ℂ, ∃ G : ℂ → ℂ,
      AnalyticOnNhd ℂ G (Metric.ball (dat.centre a.val) (dat.rad a.val)) ∧
      ∀ w ∈ Metric.ball (dat.centre a.val) (dat.rad a.val), w ≠ dat.centre a.val →
        f.val (dat.chart a.val) w = complexFibreRRTail (dat.centre a.val) _ c w + G w := by
    intro a
    obtain ⟨hm, ho⟩ := complexFibreRR_order_bound dat hD f a
    exact complexFibreRR_exists_principalPart Metric.isOpen_ball
      (Metric.mem_ball_self (dat.rad_pos a.val))
      (fun w hw hwz => dat.L_analytic_ball f a.property hw hwz) hm _ ho
  choose cc G hG hfG using hpp
  let c : ComplexFibreRRIndex D → ℂ := fun x => cc x.1 x.2
  have htail : ∀ a, complexFibreRRTailAt dat c a = complexFibreRRTail (dat.centre a.val) _ (cc a) :=
    fun a => rfl
  refine ⟨c, ?_, ?_⟩
  · rw [LinearMap.mem_ker]
    ext θ
    rw [complexFibreRRObstruction_apply, LinearMap.zero_apply]
    have hres := complexFibreRR_residue_theorem dat
      (fun q hq => Finsupp.mem_support_iff.mpr hq) f θ
    rw [← hres]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hsplit : (fun w => localDbar (dat.cutoff a.val) w *
        (f.val (dat.chart a.val) w * θ.val (dat.chart a.val) w)) =
        fun w => localDbar (dat.cutoff a.val) w *
          (complexFibreRRTailAt dat c a w * θ.val (dat.chart a.val) w) +
          localDbar (dat.cutoff a.val) w * (G a w * θ.val (dat.chart a.val) w) := by
      funext w
      by_cases hw : w ∈ Metric.ball (dat.centre a.val) (dat.rad a.val) ∧ w ≠ dat.centre a.val
      · rw [hfG a w hw.1 hw.2, htail]
        ring
      · have : w = dat.centre a.val ∨ w ∉ Metric.ball (dat.centre a.val) (dat.rad a.val) := by
          tauto
        rw [complexFibreRR_cutoff_localDbar_zero _ (dat.cutoff_eq_one_centre _) this]
        ring
    rw [hsplit, integral_add (complexFibreRRObstruction_integrable dat c a θ)
      (complexFibreRR_cutoffProduct_integrable _ (dat.cutoff_eq_one_centre _)
        (h := fun w => G a w * θ.val (dat.chart a.val) w)
        (fun w hw _ => (hG a w hw).mul (θ.property.1 _ w (dat.ball_sub_target a.val hw)))),
      complexFibreRR_cutoff_integral_analytic _ (G := fun w => G a w * θ.val (dat.chart a.val) w)
        (fun w hw => (hG a w hw).mul
        (θ.property.1 _ w (dat.ball_sub_target a.val hw))), add_zero]
  · funext x
    change (∫ w, localDbar (dat.smallCutoff x.1.val) w *
        ((w - dat.centre x.1.val) ^ (x.2 : ℕ) * f.val (dat.chart x.1.val) w)) =
      ∫ w, localDbar (dat.smallCutoff x.1.val) w *
        ((w - dat.centre x.1.val) ^ (x.2 : ℕ) * complexFibreRRTailAt dat c x.1 w)
    have hsplit : (fun w => localDbar (dat.smallCutoff x.1.val) w *
        ((w - dat.centre x.1.val) ^ (x.2 : ℕ) * f.val (dat.chart x.1.val) w)) =
        fun w => localDbar (dat.smallCutoff x.1.val) w *
          ((w - dat.centre x.1.val) ^ (x.2 : ℕ) * complexFibreRRTailAt dat c x.1 w) +
          localDbar (dat.smallCutoff x.1.val) w *
            ((w - dat.centre x.1.val) ^ (x.2 : ℕ) * G x.1 w) := by
      funext w
      by_cases hw : w ∈ Metric.ball (dat.centre x.1.val) (dat.rad x.1.val / 2) ∧
          w ≠ dat.centre x.1.val
      · rw [hfG x.1 w (dat.ball_half_sub _ hw.1) hw.2, htail]
        ring
      · have : w = dat.centre x.1.val ∨
            w ∉ Metric.ball (dat.centre x.1.val) (dat.rad x.1.val / 2) := by tauto
        rw [complexFibreRR_cutoff_localDbar_zero _ (dat.smallCutoff_eq_one_centre _) this]
        ring
    have hGa : AnalyticOnNhd ℂ (fun w => (w - dat.centre x.1.val) ^ (x.2 : ℕ) * G x.1 w)
        (Metric.ball (dat.centre x.1.val) (dat.rad x.1.val / 2)) := fun w hw =>
      (by fun_prop : AnalyticAt ℂ (fun w : ℂ => (w - dat.centre x.1.val) ^ (x.2 : ℕ)) w).mul
        (hG x.1 w (dat.ball_half_sub _ hw))
    rw [hsplit, integral_add
      (complexFibreRR_cutoffProduct_integrable _ (dat.smallCutoff_eq_one_centre _)
        (h := fun w => (w - dat.centre x.1.val) ^ (x.2 : ℕ) * complexFibreRRTailAt dat c x.1 w)
        (fun w _ hwz => (by fun_prop : AnalyticAt ℂ (fun w : ℂ =>
          (w - dat.centre x.1.val) ^ (x.2 : ℕ)) w).mul
          (complexFibreRRTailAt_analyticAt dat c x.1 hwz)))
      (complexFibreRR_cutoffProduct_integrable _ (dat.smallCutoff_eq_one_centre _)
        (h := fun w => (w - dat.centre x.1.val) ^ (x.2 : ℕ) * G x.1 w)
        (fun w hw _ => hGa w hw)),
      complexFibreRR_cutoff_integral_analytic _ hGa, add_zero]

end ArithCoh.Archimedean
