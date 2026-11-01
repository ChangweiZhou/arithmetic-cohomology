module

public import RequestProject.Archimedean.ComplexFibreAnalyticRRResidue
public import RequestProject.Archimedean.ComplexFibreAnalyticRRLaurent

/-!
# Principal parts on `X_σ` for an effective divisor

For `D ≥ 0` with point charts `dat` on `supp D`, put `m_a = D(a)` and `ι = Σ_a Fin m_a`
(so `card ι = deg D`). With the small cutoffs `ψ_a` (on `B(z_a, R_a/2)`) and the cutoffs `χ_a`:

* `complexFibreRRPrincipalMap` `Φ : L(D) → ℂ^ι`, `Φ(f)_{a,n} = ∫ ∂̄ψ_a (w - z_a)ⁿ f`;
* `complexFibreRRTailMap` `M : ℂ^ι → ℂ^ι`, the same integrals of the Laurent tails;
* `complexFibreRRObstruction` `Ob : ℂ^ι → Forms^∨`, `Ob(c)(ω) = Σ_a ∫ ∂̄χ_a · tail_a(c) · ω`.

Proved here: `ker Φ` is the constants (`complexFibreRRPrincipalMap_ker`, Liouville and the
local residue calculus), `M` is injective (`complexFibreRRTailMap_injective`), every `Φ f`
is `M c` for some `c ∈ ker Ob` (`complexFibreRRPrincipalMap_mem`, by the residue theorem),
and `(range Ob)`'s coannihilator in `Forms` is `Ω(D)`.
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
local notation "u" => complexFibreCanonicalUnitCoefficient C σ hSmooth

local instance analyticRRPrincipalPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

/-! ### Generic chart lemmas -/

/-- Smooth cutoff products are integrable. -/
theorem complexFibreRR_cutoffProduct_integrable {z₀ : ℂ} {R : ℝ}
    (χ : 𝓓(complexFibreRRBall z₀ R, ℂ)) (hχ1 : ∀ᶠ w in 𝓝 z₀, χ w = 1) {h : ℂ → ℂ}
    (hh : ∀ w ∈ Metric.ball z₀ R, w ≠ z₀ → AnalyticAt ℂ h w) :
    Integrable (fun w => localDbar χ w * h w) :=
  (complexFibreRR_cutoffProduct_contDiff χ hχ1 hh).continuous.integrable_of_hasCompactSupport
    (complexFibreRR_cutoffProduct_hasCompactSupport χ h)

/-- `∂̄χ` vanishes at the centre and outside the disc. -/
theorem complexFibreRR_cutoff_localDbar_zero {z₀ : ℂ} {R : ℝ}
    (χ : 𝓓(complexFibreRRBall z₀ R, ℂ)) (hχ1 : ∀ᶠ w in 𝓝 z₀, χ w = 1) {w : ℂ}
    (hw : w = z₀ ∨ w ∉ Metric.ball z₀ R) : localDbar χ w = 0 := by
  rcases hw with rfl | hw
  · exact (complexFibreRR_localDbar_eventually_zero χ hχ1).self_of_nhds
  · change chartDbar _ χ w = 0
    exact image_eq_zero_of_notMem_tsupport (fun h =>
      hw ((chartDbar (complexFibreRRBall z₀ R) χ).tsupport_subset h))

/-- Two integrands agreeing on the punctured disc, multiplied by `∂̄χ`, agree everywhere. -/
theorem complexFibreRR_cutoff_integrand_congr {z₀ : ℂ} {R : ℝ}
    (χ : 𝓓(complexFibreRRBall z₀ R, ℂ)) (hχ1 : ∀ᶠ w in 𝓝 z₀, χ w = 1) {F G : ℂ → ℂ}
    (h : ∀ w ∈ Metric.ball z₀ R, w ≠ z₀ → F w = G w) :
    (fun w => localDbar χ w * F w) = fun w => localDbar χ w * G w := by
  funext w
  by_cases hw : w ∈ Metric.ball z₀ R ∧ w ≠ z₀
  · rw [h w hw.1 hw.2]
  · have : w = z₀ ∨ w ∉ Metric.ball z₀ R := by tauto
    rw [complexFibreRR_cutoff_localDbar_zero χ hχ1 this, zero_mul, zero_mul]

/-- Stokes against a function holomorphic on the disc. -/
theorem complexFibreRR_cutoff_integral_analytic {z₀ : ℂ} {R : ℝ}
    (χ : 𝓓(complexFibreRRBall z₀ R, ℂ)) {G : ℂ → ℂ}
    (hG : AnalyticOnNhd ℂ G (Metric.ball z₀ R)) : (∫ w, localDbar χ w * G w) = 0 :=
  integral_localDbar_test_mul_analytic_eq_zero χ G hG

/-- Order and meromorphy transfer along an exact chart transition with an analytic nonzero
multiplier. -/
theorem complexFibreRR_order_transfer {i j : I} {Fi Fj A : ℂ → ℂ} {z : ℂ}
    (hz : z ∈ ((φ j).symm.trans (φ i)).source) (hA : AnalyticAt ℂ A z) (hA0 : A z ≠ 0)
    (hF : ∀ w ∈ ((φ j).symm.trans (φ i)).source, Fj w = A w * Fi (((φ j).symm.trans (φ i)) w)) :
    meromorphicOrderAt Fj z = meromorphicOrderAt Fi (((φ j).symm.trans (φ i)) z) ∧
      (MeromorphicAt Fj z ↔ MeromorphicAt Fi (((φ j).symm.trans (φ i)) z)) := by
  have hT := complexFibreLineFrameChart_transition_analyticOnNhd C σ hSmooth O j i z hz
  have hT' := complexFibreFrameTransition_deriv_ne_zero C σ hSmooth O j i hz
  have heq : Fj =ᶠ[𝓝 z] A * (Fi ∘ ((φ j).symm.trans (φ i))) := by
    filter_upwards [((φ j).symm.trans (φ i)).open_source.mem_nhds hz] with w hw
    exact hF w hw
  refine ⟨?_, ?_⟩
  · rw [meromorphicOrderAt_congr (heq.filter_mono nhdsWithin_le_nhds),
      meromorphicOrderAt_mul_of_ne_zero hA hA0, meromorphicOrderAt_comp_of_deriv_ne_zero hT hT']
  · rw [MeromorphicAt.meromorphicAt_congr (heq.filter_mono nhdsWithin_le_nhds), ← meromorphicAt_comp_iff_of_deriv_ne_zero hT hT']
    constructor
    · intro h
      have := (hA.inv hA0).meromorphicAt.mul h
      refine this.congr ?_
      filter_upwards [nhdsWithin_le_nhds (hA.continuousAt.eventually_ne hA0)] with w hw
      change (A w)⁻¹ * (A w * _) = _
      rw [← mul_assoc, inv_mul_cancel₀ hw, one_mul]
    · intro h
      exact hA.meromorphicAt.mul h

/-- A meromorphic function with positive order and value zero at a point where it is
otherwise holomorphic nearby is holomorphic there. -/
theorem complexFibreRR_analyticAt_of_order_pos {Ω : Set ℂ} (hΩ : IsOpen Ω) {z₀ : ℂ}
    (hz₀ : z₀ ∈ Ω) {F : ℂ → ℂ} (hF : ∀ w ∈ Ω, w ≠ z₀ → AnalyticAt ℂ F w)
    (hFm : MeromorphicAt F z₀) (ho : 0 < meromorphicOrderAt F z₀) (h0 : F z₀ = 0) :
    AnalyticAt ℂ F z₀ := by
  obtain ⟨G, hG, hGF⟩ := complexFibreRR_removable hΩ hz₀ hF hFm ho.le
  have hlim := tendsto_zero_of_meromorphicOrderAt_pos ho
  have hGz : G z₀ = 0 := by
    have hGt : Tendsto G (𝓝[≠] z₀) (𝓝 (G z₀)) :=
      (hG z₀ hz₀).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique (hGt.congr' ?_) hlim
    filter_upwards [nhdsWithin_le_nhds (hΩ.mem_nhds hz₀), self_mem_nhdsWithin] with w hw hwne
    exact hGF w hw hwne
  refine (hG z₀ hz₀).congr ?_
  filter_upwards [hΩ.mem_nhds hz₀] with w hw
  by_cases hwz : w = z₀
  · rw [hwz, hGz, h0]
  · exact hGF w hw hwz

/-- The value of a function of positive order that is holomorphic at the point is zero. -/
theorem complexFibreRR_value_zero_of_order_pos {F : ℂ → ℂ} {z₀ : ℂ} (hF : AnalyticAt ℂ F z₀)
    (ho : 0 < meromorphicOrderAt F z₀) : F z₀ = 0 :=
  tendsto_nhds_unique (hF.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_zero_of_meromorphicOrderAt_pos ho)

/-! ### Points avoiding a finite set -/

theorem complexFibreRR_eventually_not_mem {S : Finset (ComplexRationalPoint C σ)} {j : I}
    {z : ℂ} (hz : z ∈ (φ j).target) (hzS : (φ j).symm z ∉ S) :
    ∀ᶠ w in 𝓝 z, w ∈ (φ j).target ∧ (φ j).symm w ∉ S := by
  letI := complexRationalPoint_t2Space C σ
  have hcl : IsClosed (S : Set (ComplexRationalPoint C σ)) := S.finite_toSet.isClosed
  filter_upwards [(φ j).open_target.mem_nhds hz,
    ((φ j).continuousAt_symm hz).eventually (hcl.isOpen_compl.mem_nhds hzS)] with w hw hw'
  exact ⟨hw, hw'⟩

theorem complexFibreRR_eventually_ne_not_mem {S : Finset (ComplexRationalPoint C σ)} {j : I}
    {z : ℂ} (hz : z ∈ (φ j).target) :
    ∀ᶠ w in 𝓝[≠] z, w ∈ (φ j).target ∧ (φ j).symm w ∉ S := by
  classical
  have h := complexFibreRR_eventually_not_mem (S := S.erase ((φ j).symm z)) hz
    (Finset.notMem_erase _ _)
  filter_upwards [nhdsWithin_le_nhds h, self_mem_nhdsWithin] with w hw hwne
  refine ⟨hw.1, fun hS => hw.2 (Finset.mem_erase.mpr ⟨fun heq => hwne ?_, hS⟩)⟩
  rw [← (φ j).right_inv hw.1, heq, (φ j).right_inv hz]
  exact Set.mem_singleton z

/-! ### Effective divisors with point charts -/

variable {D : ComplexFibreAnalyticDivisor C σ}
  (dat : ComplexFibreRRPointCharts C σ hSmooth D.support)

namespace ComplexFibreRRPointCharts

/-- The small cutoff `ψ_q` on `B(z_q, R_q/2)`, equal to `1` near `B̄(z_q, R_q/4)`. -/
def smallCutoff (q : ComplexRationalPoint C σ) :
    𝓓(complexFibreRRBall (dat.centre q) (dat.rad q / 2), ℂ) :=
  TestFunction.postcompCLM Complex.ofRealCLM
    (chartCompactTargetCutoff (complexFibreRRBall (dat.centre q) (dat.rad q / 2))
      (Metric.closedBall (dat.centre q) (dat.rad q / 4)) (isCompact_closedBall _ _)
      (Metric.closedBall_subset_ball (by linarith [dat.rad_pos q])))

theorem smallCutoff_eq_one_centre (q : ComplexRationalPoint C σ) :
    ∀ᶠ x in 𝓝 (dat.centre q), dat.smallCutoff q x = 1 := by
  have h := (chartCompactTargetCutoff_eq_one_nhds
    (complexFibreRRBall (dat.centre q) (dat.rad q / 2)) _ (isCompact_closedBall _ _)
      (Metric.closedBall_subset_ball (by linarith [dat.rad_pos q]))).filter_mono
    (nhds_le_nhdsSet (Metric.mem_closedBall_self (by linarith [dat.rad_pos q] :
      (0 : ℝ) ≤ dat.rad q / 4)))
  filter_upwards [h] with w hw
  change ((_ : ℝ) : ℂ) = 1
  rw [hw]
  simp

theorem ball_half_sub (q : ComplexRationalPoint C σ) :
    Metric.ball (dat.centre q) (dat.rad q / 2) ⊆ Metric.ball (dat.centre q) (dat.rad q) :=
  Metric.ball_subset_ball (by linarith [dat.rad_pos q])

/-- On the disc of `a`, the only point of `supp D` is `a`. -/
theorem symm_not_mem_of_ball {a : ComplexRationalPoint C σ} (ha : a ∈ D.support) {w : ℂ}
    (hw : w ∈ Metric.ball (dat.centre a) (dat.rad a)) (hwz : w ≠ dat.centre a) :
    (φ (dat.chart a)).symm w ∉ D.support := by
  intro hS
  have hwt := dat.ball_sub_target a hw
  by_cases heq : (φ (dat.chart a)).symm w = a
  · apply hwz
    rw [← (φ (dat.chart a)).right_inv hwt, heq]
  · exact dat.symm_ne_of_mem_ball ha hS (Metric.ball_subset_closedBall hw) heq rfl

/-- A function in `L(D)` is holomorphic on the punctured disc of `a`. -/
theorem L_analytic_ball (f : complexFibreAnalyticLSubmodule C σ hSmooth D)
    {a : ComplexRationalPoint C σ} (ha : a ∈ D.support) {w : ℂ}
    (hw : w ∈ Metric.ball (dat.centre a) (dat.rad a)) (hwz : w ≠ dat.centre a) :
    AnalyticAt ℂ (f.val (dat.chart a)) w :=
  f.property.1 _ w (dat.ball_sub_target a hw)
    (Finsupp.notMem_support_iff.mp (dat.symm_not_mem_of_ball ha hw hwz))

end ComplexFibreRRPointCharts

/-- The index set `Σ_a Fin m_a`. -/
abbrev ComplexFibreRRIndex (D : ComplexFibreAnalyticDivisor C σ) :=
  Σ a : D.support, Fin (D a.val).toNat

/-- The Laurent tail at `a` with coefficients `c`. -/
def complexFibreRRTailAt (c : ComplexFibreRRIndex D → ℂ) (a : D.support) : ℂ → ℂ :=
  complexFibreRRTail (dat.centre a.val) (D a.val).toNat (fun k => c ⟨a, k⟩)

theorem complexFibreRRTailAt_analyticAt (c : ComplexFibreRRIndex D → ℂ) (a : D.support)
    {w : ℂ} (hw : w ≠ dat.centre a.val) : AnalyticAt ℂ (complexFibreRRTailAt dat c a) w :=
  complexFibreRRTail_analyticAt _ _ _ hw

/-! ### The maps `Φ`, `M`, `Ob` -/

/-- **`Φ`**: the principal-part integrals. -/
def complexFibreRRPrincipalMap :
    complexFibreAnalyticLSubmodule C σ hSmooth D →ₗ[ℂ] (ComplexFibreRRIndex D → ℂ) where
  toFun f x := ∫ w, localDbar (dat.smallCutoff x.1.val) w *
    ((w - dat.centre x.1.val) ^ (x.2 : ℕ) * f.val (dat.chart x.1.val) w)
  map_add' f g := by
    funext x
    have hint : ∀ h : complexFibreAnalyticLSubmodule C σ hSmooth D, Integrable (fun w =>
        localDbar (dat.smallCutoff x.1.val) w *
          ((w - dat.centre x.1.val) ^ (x.2 : ℕ) * h.val (dat.chart x.1.val) w)) := fun h =>
      complexFibreRR_cutoffProduct_integrable _ (dat.smallCutoff_eq_one_centre _)
        (fun w hw hwz => (by fun_prop : AnalyticAt ℂ (fun w : ℂ =>
          (w - dat.centre x.1.val) ^ (x.2 : ℕ)) w).mul
          (dat.L_analytic_ball h x.1.property (dat.ball_half_sub _ hw) hwz))
    simp only [Pi.add_apply]
    rw [← integral_add (hint f) (hint g)]
    congr 1
    funext w
    change _ * (_ * (f.val _ w + g.val _ w)) = _
    ring
  map_smul' a f := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [← integral_const_mul]
    congr 1
    funext w
    change _ * (_ * (a * f.val _ w)) = _
    ring

/-- **`M`**: the principal-part integrals of Laurent tails. -/
def complexFibreRRTailMap : (ComplexFibreRRIndex D → ℂ) →ₗ[ℂ] (ComplexFibreRRIndex D → ℂ) where
  toFun c x := ∫ w, localDbar (dat.smallCutoff x.1.val) w *
    ((w - dat.centre x.1.val) ^ (x.2 : ℕ) * complexFibreRRTailAt dat c x.1 w)
  map_add' c c' := by
    funext x
    have hint : ∀ c : ComplexFibreRRIndex D → ℂ, Integrable (fun w =>
        localDbar (dat.smallCutoff x.1.val) w *
          ((w - dat.centre x.1.val) ^ (x.2 : ℕ) * complexFibreRRTailAt dat c x.1 w)) := fun c =>
      complexFibreRR_cutoffProduct_integrable _ (dat.smallCutoff_eq_one_centre _)
        (fun w _ hwz => (by fun_prop : AnalyticAt ℂ (fun w : ℂ =>
          (w - dat.centre x.1.val) ^ (x.2 : ℕ)) w).mul
          (complexFibreRRTailAt_analyticAt dat c x.1 hwz))
    simp only [Pi.add_apply]
    rw [← integral_add (hint c) (hint c')]
    congr 1
    funext w
    simp only [complexFibreRRTailAt]
    rw [show (fun k => (c + c') ⟨x.1, k⟩) = (fun k => c ⟨x.1, k⟩) + fun k => c' ⟨x.1, k⟩
      from rfl, complexFibreRRTail_add]
    ring
  map_smul' a c := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [← integral_const_mul]
    congr 1
    funext w
    simp only [complexFibreRRTailAt]
    rw [show (fun k => (a • c) ⟨x.1, k⟩) = a • fun k => c ⟨x.1, k⟩ from rfl,
      complexFibreRRTail_smul]
    ring

theorem complexFibreRRObstruction_integrable (c : ComplexFibreRRIndex D → ℂ) (a : D.support)
    (θ : Forms) : Integrable (fun w => localDbar (dat.cutoff a.val) w *
      (complexFibreRRTailAt dat c a w * θ.val (dat.chart a.val) w)) :=
  complexFibreRR_cutoffProduct_integrable _ (dat.cutoff_eq_one_centre _)
    (fun w hw hwz => (complexFibreRRTailAt_analyticAt dat c a hwz).mul
      (θ.property.1 _ w (dat.ball_sub_target a.val hw)))

/-- **`Ob`**: the obstruction pairing `Ob(c)(θ) = Σ_a ∫ ∂̄χ_a · tail_a(c) · θ`. -/
def complexFibreRRObstruction :
    (ComplexFibreRRIndex D → ℂ) →ₗ[ℂ] Module.Dual ℂ Forms where
  toFun c :=
    { toFun := fun θ => ∑ a : D.support, ∫ w, localDbar (dat.cutoff a.val) w *
        (complexFibreRRTailAt dat c a w * θ.val (dat.chart a.val) w)
      map_add' := fun θ θ' => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← integral_add (complexFibreRRObstruction_integrable dat c a θ)
          (complexFibreRRObstruction_integrable dat c a θ')]
        congr 1
        funext w
        change _ * (_ * (θ.val _ w + θ'.val _ w)) = _
        ring
      map_smul' := fun b θ => by
        simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← integral_const_mul]
        congr 1
        funext w
        change _ * (_ * (b * θ.val _ w)) = _
        ring }
  map_add' c c' := by
    ext θ
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← integral_add (complexFibreRRObstruction_integrable dat c a θ)
      (complexFibreRRObstruction_integrable dat c' a θ)]
    congr 1
    funext w
    simp only [complexFibreRRTailAt]
    rw [show (fun k => (c + c') ⟨a, k⟩) = (fun k => c ⟨a, k⟩) + fun k => c' ⟨a, k⟩ from rfl,
      complexFibreRRTail_add]
    ring
  map_smul' b c := by
    ext θ
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
      smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← integral_const_mul]
    congr 1
    funext w
    simp only [complexFibreRRTailAt]
    rw [show (fun k => (b • c) ⟨a, k⟩) = b • fun k => c ⟨a, k⟩ from rfl,
      complexFibreRRTail_smul]
    ring

theorem complexFibreRRObstruction_apply (c : ComplexFibreRRIndex D → ℂ) (θ : Forms) :
    complexFibreRRObstruction dat c θ = ∑ a : D.support, ∫ w, localDbar (dat.cutoff a.val) w *
      (complexFibreRRTailAt dat c a w * θ.val (dat.chart a.val) w) := rfl

end ArithCoh.Archimedean
