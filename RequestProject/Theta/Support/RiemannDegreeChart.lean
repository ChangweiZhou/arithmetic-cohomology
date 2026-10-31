module

public import RequestProject.Theta.Support.RiemannDegree

/-!
# Riemann's theorem, layer R6 (the chart computation at one zero)

Plan step R6 (`docs/Jorgenson/RIEMANN_THEOREM_PLAN.md`). In the chart of a zero `q`, with the bump
`χ = b_q` (a test function on `B(c_q, 2R_q)`), `f = θ(L_q − e)` and `s = ⟨Y⁻¹ Im(L_q − e), ω⟩`:

  `Σ_k cutDensity_q,k = χ Σ_k ∂̄G_k∧ω_k + ∂̄χ · f′/f + ∂̄χ · 2πi s`,

and the last two terms integrate to `−π ord_q(f)` (argument principle, `integral_localDbar_mul_logDeriv`)
and `−∫ χ Σ_k ∂̄G_k∧ω_k` (integration by parts, `integral_localDbar_mul_smooth`, with
`2πi ∂̄s = Σ_k ∂̄G_k∧ω_k`). Hence (**`sum_integral_cutDensity_chart`**)

  `Σ_k ∫_{chart q} cutDensity_q,k = −π ord_q`.
-/

@[expose] public noncomputable section

open Set Complex Matrix Filter MeasureTheory TopologicalSpace
open scoped Topology Real ContDiff Distributions

set_option linter.unusedSectionVars false

namespace ArithCoh.Theta

open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Archimedean (localDbar)

/-- Integrability of `∂̄χ · g` when `g` is continuous on the domain except at a point where
`χ = 1`. -/
theorem integrable_localDbar_mul_off {Ω₀ : Opens ℂ} (χ : 𝓓(Ω₀, ℂ)) {a : ℂ}
    (ha : ∀ᶠ z in 𝓝 a, χ z = 1) {g : ℂ → ℂ}
    (hg : ∀ z ∈ (Ω₀ : Set ℂ), z ≠ a → ContinuousAt g z) :
    Integrable fun z => localDbar χ z * g z := by
  have hd : Continuous (localDbar χ) :=
    (ArithCoh.Archimedean.chartDbar Ω₀ χ).contDiff.continuous
  have hsupp : tsupport (localDbar χ) ⊆ Ω₀ :=
    (ArithCoh.Archimedean.chartDbar_support Ω₀ χ).trans χ.tsupport_subset
  have hc : Continuous fun z => localDbar χ z * g z := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    by_cases hza : z = a
    · subst hza
      have h0 := ArithCoh.Archimedean.complexFibreRR_localDbar_eventually_zero χ ha
      refine continuousAt_const (y := (0 : ℂ)) |>.congr ?_
      filter_upwards [h0] with w hw
      simp [hw]
    by_cases hz : z ∈ (Ω₀ : Set ℂ)
    · exact hd.continuousAt.mul (hg z hz hza)
    · have hz' : z ∉ tsupport (localDbar χ) := fun h => hz (hsupp h)
      have h0 : (fun z => localDbar χ z * g z) =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hz'] with w hw
        rw [image_eq_zero_of_notMem_tsupport hw, zero_mul]
      exact continuousAt_const.congr h0.symm
  exact hc.integrable_of_hasCompactSupport
    ((ArithCoh.Archimedean.chartDbar Ω₀ χ).hasCompactSupport).mul_right

theorem thetaImCorr_eq_sum_single {κ : Type*} [Fintype κ] [DecidableEq κ] (Ω : Matrix κ κ ℂ)
    (z u : κ → ℂ) : thetaImCorr Ω z u = ∑ k, thetaImCorr Ω z (Pi.single k 1) * u k := by
  simp only [thetaImCorr_single]
  rfl

universe u w

variable {M : Type u} [TopologicalSpace M] {S : FiniteHolAtlas M}
variable {κ : Type w} [Fintype κ] [DecidableEq κ]
variable [CompactSpace M] [T2Space M] [PreconnectedSpace M]

namespace NondegChainMarking

variable {m : NondegChainMarking S κ} {p₀ : M} {e : κ → ℂ}

namespace ZeroDisc

variable {q : M} (D : m.ZeroDisc p₀ e q)

/-- The disc `B(c, 2R)` as an open set. -/
def Ω₀ : Opens ℂ := ⟨Metric.ball D.c (2 * D.R), Metric.isOpen_ball⟩

/-- The complex bump. -/
def bumpC (z : ℂ) : ℂ := (D.bump z : ℂ)

theorem tsupport_bump : tsupport D.bump ⊆ Metric.closedBall D.c D.R := by
  have h : D.bump = ⇑D.bumpF := rfl
  rw [h, D.bumpF.tsupport_eq]
  exact subset_rfl

/-- The bump as a test function on `B(c, 2R)`. -/
def test : 𝓓(D.Ω₀, ℂ) where
  toFun := D.bumpC
  contDiff' := ofRealCLM.contDiff.comp D.contDiff_bump
  hasCompactSupport' :=
    (HasCompactSupport.comp_left (g := ((↑) : ℝ → ℂ)) D.bumpF.hasCompactSupport ofReal_zero)
  tsupport_subset' := (tsupport_comp_subset (g := ((↑) : ℝ → ℂ)) ofReal_zero D.bump).trans
    (D.tsupport_bump.trans D.closedBall_sub_ball)

theorem test_apply (z : ℂ) : D.test z = (D.bump z : ℂ) := rfl

theorem bumpC_eventually_zero {z : ℂ} (hz : z ∉ Metric.closedBall D.c D.R) :
    ∀ᶠ w in 𝓝 z, D.bumpC w = 0 := by
  filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hz] with w hw
  simp [bumpC, D.bump_eq_zero hw]

theorem localDbar_test_eq_zero_of_not_mem {z : ℂ} (hz : z ∉ Metric.closedBall D.c D.R) :
    localDbar D.test z = 0 :=
  localDbar_eq_zero_of_eventuallyEq_const (c := 0) (D.bumpC_eventually_zero hz)

theorem test_eventually_one : ∀ᶠ z in 𝓝 D.c, D.test z = 1 := by
  filter_upwards [Metric.closedBall_mem_nhds D.c (half_pos D.R_pos)] with z hz
  rw [test_apply, D.bump_eq_one hz, ofReal_one]

theorem localDbar_test_center : localDbar D.test D.c = 0 :=
  (ArithCoh.Archimedean.complexFibreRR_localDbar_eventually_zero D.test
    D.test_eventually_one).self_of_nhds

/-- Where `∂̄χ ≠ 0` we are in the punctured disc. -/
theorem mem_of_localDbar_test_ne {z : ℂ} (hz : localDbar D.test z ≠ 0) :
    z ∈ Metric.ball D.c (2 * D.R) ∧ z ≠ D.c := by
  refine ⟨?_, fun h => hz (h ▸ D.localDbar_test_center)⟩
  by_contra hb
  exact hz (D.localDbar_test_eq_zero_of_not_mem fun h => hb (D.closedBall_sub_ball h))

theorem ball_sub_target :
    Metric.ball D.c (2 * D.R) ⊆ (S.chart (atlasChartIdx S q)).target := D.ball_sub

/-- The holomorphic function `f = θ(L − e)`. -/
def thetaF (w : ℂ) : ℂ := riemannTheta m.periodMatrix (D.L w - e)

/-- The smooth term `s = ⟨Y⁻¹ Im(L − e), ω⟩`. -/
def sCorr (w : ℂ) : ℂ :=
  thetaImCorr m.periodMatrix (D.L w - e)
    (fun l => (m.normalizedBasis l).1 (atlasChartIdx S q) w)

theorem holo_on_ball (l : κ) :
    DifferentiableOn ℂ ((m.normalizedBasis l).1 (atlasChartIdx S q))
      (Metric.ball D.c (2 * D.R)) :=
  ((m.normalizedBasis l).2.1 _).mono D.ball_sub

theorem contDiffOn_sCorr :
    ContDiffOn ℝ ∞ (fun w => 2 * π * I * D.sCorr w) (Metric.ball D.c (2 * D.R)) := by
  refine contDiffOn_const.mul ?_
  have hL : ContDiffOn ℝ ∞ (fun w => D.L w - e) (Metric.ball D.c (2 * D.R)) :=
    ((D.lift.differentiableOn.sub_const e).contDiffOn Metric.isOpen_ball).restrict_scalars ℝ
  have hω : ∀ l, ContDiffOn ℝ ∞ ((m.normalizedBasis l).1 (atlasChartIdx S q))
      (Metric.ball D.c (2 * D.R)) := fun l =>
    ((D.holo_on_ball l).contDiffOn Metric.isOpen_ball).restrict_scalars ℝ
  have : D.sCorr = fun w => ∑ k,
      thetaImCorr m.periodMatrix (D.L w - e) (Pi.single k 1) *
        (m.normalizedBasis k).1 (atlasChartIdx S q) w := by
    funext w; exact thetaImCorr_eq_sum_single _ _ _
  rw [this]
  exact ContDiffOn.sum fun k _ =>
    ((contDiff_thetaImCorr _ _).comp_contDiffOn hL).mul (hω k)

/-- **`2πi ∂̄s = Σ_k ∂̄G_k ∧ ω_k`** on the disc. -/
theorem localDbar_sCorr {z : ℂ} (hz : z ∈ Metric.ball D.c (2 * D.R)) :
    localDbar (fun w => 2 * π * I * D.sCorr w) z =
      ∑ k, m.corrDensity k (atlasChartIdx S q) z := by
  set i := atlasChartIdx S q
  have hnh : Metric.ball D.c (2 * D.R) ∈ 𝓝 z := Metric.isOpen_ball.mem_nhds hz
  have hLd : DifferentiableAt ℂ (fun w => D.L w - e) z :=
    (D.lift.differentiableOn.differentiableAt hnh).sub_const e
  have hy : ∀ k, DifferentiableAt ℝ
      (fun w => thetaImCorr m.periodMatrix (D.L w - e) (Pi.single k 1)) z := fun k =>
    ((contDiff_thetaImCorr _ _).differentiable (by simp) _).comp z (hLd.restrictScalars ℝ)
  have hωd : ∀ k, DifferentiableAt ℂ ((m.normalizedBasis k).1 i) z := fun k =>
    (D.holo_on_ball k).differentiableAt hnh
  have hs : (fun w => 2 * π * I * D.sCorr w) = fun w => ∑ k, 2 * π * I *
      (thetaImCorr m.periodMatrix (D.L w - e) (Pi.single k 1) * (m.normalizedBasis k).1 i w) := by
    funext w; rw [sCorr, thetaImCorr_eq_sum_single, Finset.mul_sum]
  rw [hs, localDbar_finset_sum (f := fun k w => 2 * π * I *
      (thetaImCorr m.periodMatrix (D.L w - e) (Pi.single k 1) * (m.normalizedBasis k).1 i w)) _
    fun k _ => (((hy k).mul ((hωd k).restrictScalars ℝ)).const_mul _)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [localDbar_const_mul (f := fun w => thetaImCorr m.periodMatrix (D.L w - e) (Pi.single k 1) *
      (m.normalizedBasis k).1 i w) _ ((hy k).mul ((hωd k).restrictScalars ℝ)),
    localDbar_mul (f := fun w => thetaImCorr m.periodMatrix (D.L w - e) (Pi.single k 1))
      (g := (m.normalizedBasis k).1 i) (hy k) ((hωd k).restrictScalars ℝ), localDbar_eq_zero_of_holo (hωd k),
    localDbar_thetaImCorr m.periodMatrix (D.deriv z hz) e]
  simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, mul_zero, add_zero, corrDensity]
  have hl : ∑ l, (((imMat m.periodMatrix)⁻¹ k l : ℝ) : ℂ) *
      ((starRingEnd ℂ) ((m.normalizedBasis l).1 i z) * (m.normalizedBasis k).1 i z) =
      (∑ l, (((imMat m.periodMatrix)⁻¹ k l : ℝ) : ℂ) *
        (starRingEnd ℂ) ((m.normalizedBasis l).1 i z)) * (m.normalizedBasis k).1 i z := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => by ring
  have hcol : ∀ f : κ → κ → ℂ, (∑ x, ∑ l, if x = k then f x l else 0) = ∑ l, f k l := by
    intro f
    rw [Finset.sum_eq_single k (fun b _ hb => by simp [hb]) (by simp)]
    simp
  rw [hl, hcol]
  set T := ∑ l, (((imMat m.periodMatrix)⁻¹ k l : ℝ) : ℂ) *
      (starRingEnd ℂ) ((m.normalizedBasis l).1 i z)
  linear_combination (T * (m.normalizedBasis k).1 i z * π) * I_sq

/-- The pointwise decomposition of `∂̄χ Σ_k G_k ω_k` on the plane. -/
theorem localDbar_test_mul_sumG (z : ℂ) :
    localDbar D.test z * ∑ k, m.corrLogDeriv p₀ e (Pi.single k 1)
        ((S.chart (atlasChartIdx S q)).symm z) * (m.normalizedBasis k).1 (atlasChartIdx S q) z =
      localDbar D.test z * (1 * _root_.deriv D.thetaF z / D.thetaF z) +
        localDbar D.test z * (2 * π * I * D.sCorr z) := by
  by_cases h0 : localDbar D.test z = 0
  · simp [h0]
  obtain ⟨hz, hzc⟩ := D.mem_of_localDbar_test_ne h0
  have hθ := D.isolated z hz hzc
  have hG : ∀ k, m.corrLogDeriv p₀ e (Pi.single k 1) ((S.chart (atlasChartIdx S q)).symm z) =
      thetaLogDerivCorr m.periodMatrix (D.L z - e) (Pi.single k 1) := fun k =>
    D.lift.corrLogDeriv_eq e _ hz hθ
  simp only [hG]
  rw [sum_thetaLogDerivCorr_single, ← mul_add]
  congr 1
  have := D.lift.logDeriv_theta_eq_corr D.deriv e hz
  rw [one_mul, sCorr]
  change _ = _root_.deriv (fun w => riemannTheta m.periodMatrix (D.L w - e)) z /
    riemannTheta m.periodMatrix (D.L z - e) + _
  rw [this]
  ring

theorem symm_not_mem_thetaZeros {z : ℂ} (hz : z ∈ Metric.ball D.c (2 * D.R)) (hzc : z ≠ D.c) :
    (S.chart (atlasChartIdx S q)).symm z ∉ m.thetaZeros p₀ e := by
  have := D.isolated z hz hzc
  rwa [Ne, D.lift.theta_eq_zero_iff e hz] at this

theorem continuousAt_sumG {z : ℂ} (hz : z ∈ Metric.ball D.c (2 * D.R)) (hzc : z ≠ D.c) (k : κ) :
    ContinuousAt (fun z => m.corrLogDeriv p₀ e (Pi.single k 1)
      ((S.chart (atlasChartIdx S q)).symm z) * (m.normalizedBasis k).1 (atlasChartIdx S q) z) z :=
  (contDiffAt_G_comp e _ _ (D.ball_sub hz) (D.symm_not_mem_thetaZeros hz hzc)).continuousAt.mul
    ((D.holo_on_ball k).continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hz))

end ZeroDisc

variable (Dall : ∀ q : M, m.ZeroDisc p₀ e q)

/-- **The chart computation at one zero**: `Σ_k ∫_{chart q} cutDensity_q,k = −π ord_q`. -/
theorem sum_integral_cutDensity_chart (he : e ∈ m.goodSet p₀) (q : M) :
    ∑ k, ∫ z in (S.chart (atlasChartIdx S q)).target,
      cutDensity Dall q k (atlasChartIdx S q) z =
      -(π : ℂ) * (analyticOrderNatAt (Dall q).thetaF (Dall q).c : ℂ) := by
  set D := Dall q
  set i := atlasChartIdx S q
  set χ := D.test
  have hR2 : 0 < 2 * D.R := by linarith [D.R_pos]
  have hcΩ : D.c ∈ (D.Ω₀ : Set ℂ) := Metric.mem_ball_self hR2
  have hΩt : (D.Ω₀ : Set ℂ) ⊆ (S.chart i).target := D.ball_sub
  -- (1) from the chart integral to a plane integral
  set g : κ → ℂ → ℂ := fun k z => χ z * m.corrDensity k i z +
    localDbar χ z * (m.corrLogDeriv p₀ e (Pi.single k 1) ((S.chart i).symm z) *
      (m.normalizedBasis k).1 i z)
  have hout : ∀ z, z ∉ Metric.closedBall D.c D.R → χ z = 0 ∧ localDbar χ z = 0 := fun z hz =>
    ⟨by show D.test z = 0; rw [ZeroDisc.test_apply, D.bump_eq_zero hz, ofReal_zero],
      D.localDbar_test_eq_zero_of_not_mem hz⟩
  have h1 : ∀ k, ∫ z in (S.chart i).target, cutDensity Dall q k i z = ∫ z, g k z := by
    intro k
    have hb : ∀ w ∈ (S.chart i).target, ((D.bumpM ((S.chart i).symm w) : ℝ) : ℂ) = χ w :=
      fun w hw => by rw [ZeroDisc.bumpM, chartPull_symm hw]; rfl
    calc ∫ z in (S.chart i).target, cutDensity Dall q k i z
        = ∫ z in (S.chart i).target, g k z := by
          refine setIntegral_congr_fun (S.chart i).open_target.measurableSet fun z hz => ?_
          have hev : (fun w => ((D.bumpM ((S.chart i).symm w) : ℝ) : ℂ)) =ᶠ[𝓝 z] χ := by
            filter_upwards [(S.chart i).open_target.mem_nhds hz] with w hw
            exact hb w hw
          simp only [cutDensity, g]
          rw [hb z hz, localDbar_congr hev, mul_assoc]
      _ = ∫ z, g k z := by
          refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
          obtain ⟨a, b⟩ := hout z fun h => hz (D.closedBall_sub_target h)
          simp only [g, a, b, zero_mul, add_zero]
  -- (2) integrability
  have hcorrC : ∀ k, ContinuousOn (m.corrDensity k i) D.Ω₀ := fun k =>
    (m.corrDensity_continuousOn k i).mono hΩt
  have hA : ∀ k, Integrable fun z => χ z * m.corrDensity k i z := fun k =>
    integrable_mul_of_tsupport_subset χ.contDiff.continuous χ.hasCompactSupport χ.tsupport_subset
      (hcorrC k)
  have hB : ∀ k, Integrable fun z => localDbar χ z * (m.corrLogDeriv p₀ e (Pi.single k 1)
      ((S.chart i).symm z) * (m.normalizedBasis k).1 i z) := fun k =>
    integrable_localDbar_mul_off χ D.test_eventually_one fun z hz hzc =>
      D.continuousAt_sumG hz hzc k
  have hg : ∀ k, Integrable (g k) := fun k => (hA k).add (hB k)
  rw [Finset.sum_congr rfl fun k _ => h1 k, ← integral_finset_sum _ fun k _ => hg k]
  -- (3) the pointwise decomposition
  set f := D.thetaF
  have hpt : (fun z => ∑ k, g k z) = fun z => (χ z * ∑ k, m.corrDensity k i z +
      localDbar χ z * (1 * deriv f z / f z)) + localDbar χ z * (2 * π * I * D.sCorr z) := by
    funext z
    simp only [g, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [add_assoc, ← D.localDbar_test_mul_sumG z]
  rw [hpt]
  -- (4) integrability of the three pieces
  have hAs : Integrable fun z => χ z * ∑ k, m.corrDensity k i z :=
    integrable_mul_of_tsupport_subset χ.contDiff.continuous χ.hasCompactSupport χ.tsupport_subset
      (continuousOn_finset_sum _ fun k _ => hcorrC k)
  have hfa : AnalyticOnNhd ℂ f D.Ω₀ := fun z hz => D.lift.analyticAt_theta e hz
  have hBs : Integrable fun z => localDbar χ z * (1 * deriv f z / f z) := by
    refine integrable_localDbar_mul_off χ D.test_eventually_one fun z hz hzc => ?_
    have hfz : f z ≠ 0 := D.isolated z hz hzc
    exact continuousAt_const.mul ((hfa z hz).deriv.continuousAt) |>.div
      (hfa z hz).continuousAt hfz
  have hCs : Integrable fun z => localDbar χ z * (2 * π * I * D.sCorr z) :=
    integrable_localDbar_mul χ D.contDiffOn_sCorr.continuousOn
  have hAB : Integrable fun z => χ z * ∑ k, m.corrDensity k i z +
      localDbar χ z * (1 * deriv f z / f z) := hAs.add hBs
  rw [integral_add hAB hCs, integral_add hAs hBs]
  -- (5) the argument principle
  have hfin : analyticOrderAt f D.c ≠ ⊤ := by
    have h := thetaPullbackOrderChain_ne_top (m := m) (p₀ := p₀) e he q
    rwa [thetaPullbackOrderChain_eq e q D.lift hcΩ] at h
  have hzero : ∀ z ∈ (D.Ω₀ : Set ℂ), f z = 0 → z ∈ ({D.c} : Finset ℂ) := by
    intro z hz hfz
    by_contra hzc
    exact D.isolated z hz (by simpa using hzc) hfz
  have hres := integral_localDbar_mul_logDeriv χ (P := {D.c}) (by simpa using hcΩ)
    (by simpa using D.test_eventually_one) hfa (h := fun _ => 1)
    (fun _ _ => analyticAt_const) hzero (by simpa using hfin)
  rw [hres]
  -- (6) integration by parts
  have hparts := integral_localDbar_mul_smooth χ D.contDiffOn_sCorr
  have hpt2 : (fun z => χ z * localDbar (fun w => 2 * π * I * D.sCorr w) z) =
      fun z => χ z * ∑ k, m.corrDensity k i z := by
    funext z
    by_cases hz : z ∈ (D.Ω₀ : Set ℂ)
    · rw [D.localDbar_sCorr hz]
    · have : χ z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (χ.tsupport_subset h)
      simp [this]
  rw [hparts, hpt2]
  simp


end NondegChainMarking

end ArithCoh.Theta

namespace ArithCoh.Theta

open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Archimedean (localDbar)

universe u' w'

variable {M : Type u'} [TopologicalSpace M] {S : FiniteHolAtlas M}
variable {κ : Type w'} [Fintype κ] [DecidableEq κ]
variable [CompactSpace M] [T2Space M] [PreconnectedSpace M]

namespace NondegChainMarking

variable {m : NondegChainMarking S κ} {p₀ : M}

/-- **Degree `g` of the theta pullback** (plan step R6): if `θ(AJ(·) − e) ≢ 0`, its zeros, counted
with the vanishing orders `thetaPullbackOrderChain`, number exactly `g`. -/
theorem sum_thetaPullbackOrderChain_eq_genus (e : κ → ℂ) (he : e ∈ m.goodSet p₀) :
    ∑ q ∈ (finite_thetaZeros (m := m) (p₀ := p₀) e he).toFinset,
      m.thetaPullbackOrderChain p₀ e q = (genus S : ℕ∞) := by
  letI := S.fintype
  obtain ⟨D, hD⟩ := exists_zeroDiscs (m := m) (p₀ := p₀) e he
  set Zf := (finite_thetaZeros (m := m) (p₀ := p₀) e he).toFinset
  have hZf : ∀ p, p ∈ Zf ↔ p ∈ m.thetaZeros p₀ e := fun p => Set.Finite.mem_toFinset _
  obtain ⟨P⟩ := exists_smoothChartPartition S
  set ρ : S.ι → ℂ → ℂ := fun i z => ((P.toPartitionOfUnity i ((S.chart i).symm z) : ℝ) : ℂ)
  have hρc : ∀ i, ContinuousOn (ρ i) (S.chart i).target := fun i =>
    continuous_ofReal.comp_continuousOn
      ((P.toPartitionOfUnity i).continuous.comp_continuousOn (S.chart i).continuousOn_symm)
  have hint : ∀ i {h : ℂ → ℂ}, ContinuousOn h (S.chart i).target →
      IntegrableOn (fun z => ρ i z * h z) (S.chart i).target := fun i h hh =>
    integrableOn_target_of_vanishC i ((hρc i).mul hh) (isClosed_tsupport _).isCompact
      (P.subordinate i) fun z _ hz => by
        simp [ρ, image_eq_zero_of_notMem_tsupport hz]
  -- Stokes for each `k`, expanded
  have hk : ∀ k, (∑ i, ∫ z in (S.chart i).target, ρ i z * m.corrDensity k i z) -
      ∑ q ∈ Zf, ∫ z in (S.chart (atlasChartIdx S q)).target,
        cutDensity D q k (atlasChartIdx S q) z = 0 := by
    intro k
    have hS := sum_integral_dbar_mul_holForm_eq_zero P (chartSmooth_re_F D Zf hZf hD k)
      (chartSmooth_im_F D Zf hZf hD k) (m.normalizedBasis k)
    have hpt : ∀ i, ∫ z in (S.chart i).target, ρ i z *
        (localDbar (Fk D Zf k ∘ (S.chart i).symm) z * (m.normalizedBasis k).1 i z) =
        (∫ z in (S.chart i).target, ρ i z * m.corrDensity k i z) -
          ∑ q ∈ Zf, ∫ z in (S.chart i).target, ρ i z * cutDensity D q k i z := by
      intro i
      rw [setIntegral_congr_fun (S.chart i).open_target.measurableSet fun z hz => by
        rw [show (Fk D Zf k ∘ (S.chart i).symm) = fun w => Fk D Zf k ((S.chart i).symm w) from rfl,
          localDbar_F_mul D Zf hZf hD k hz, mul_sub, Finset.mul_sum]]
      have hcut : ∀ q ∈ Zf, IntegrableOn (fun z => ρ i z * cutDensity D q k i z)
          (S.chart i).target := fun q hq => hint i (continuousOn_cutDensity D Zf hZf hD hq k i)
      rw [integral_sub (hint i (m.corrDensity_continuousOn k i))
        (integrable_finset_sum _ hcut), integral_finset_sum _ hcut]
    rw [← hS, Finset.sum_congr rfl fun i _ => hpt i, Finset.sum_sub_distrib, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun q hq => ?_
    exact (sum_integral_cutDensity D Zf hZf P.toChartPartition hD hq k).symm
  have htot := Finset.sum_eq_zero (s := Finset.univ) fun k _ => hk k
  rw [Finset.sum_sub_distrib, m.sum_corrDensity_eq P.toChartPartition, Finset.sum_comm,
    Finset.sum_congr rfl fun q _ => sum_integral_cutDensity_chart D he q] at htot
  -- `−π g + π Σ ord = 0`
  have hord : ∀ q ∈ Zf, m.thetaPullbackOrderChain p₀ e q =
      (analyticOrderNatAt (D q).thetaF (D q).c : ℕ∞) := by
    intro q _
    have hc : (D q).c ∈ Metric.ball (D q).c (2 * (D q).R) :=
      Metric.mem_ball_self (by linarith [(D q).R_pos])
    have h := thetaPullbackOrderChain_eq e q (D q).lift hc
    have hfin := thetaPullbackOrderChain_ne_top (m := m) (p₀ := p₀) e he q
    rw [h] at hfin ⊢
    exact (Nat.cast_analyticOrderNatAt hfin).symm
  rw [Finset.sum_congr rfl hord]
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hC : (∑ q ∈ Zf, (analyticOrderNatAt (D q).thetaF (D q).c : ℂ)) = (genus S : ℂ) := by
    simp only [← Finset.mul_sum] at htot
    have : (π : ℂ) * ((∑ q ∈ Zf, (analyticOrderNatAt (D q).thetaF (D q).c : ℂ)) -
        (genus S : ℂ)) = 0 := by linear_combination htot
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hπ)
  have hN : ∑ q ∈ Zf, analyticOrderNatAt (D q).thetaF (D q).c = genus S := by
    exact_mod_cast hC
  rw [← hN]
  push_cast
  rfl

end NondegChainMarking

end ArithCoh.Theta

namespace ArithCoh.Theta

/-- A multiset of cardinality `n` is the multiset of values of some `Fin n → α`. -/
theorem Multiset.exists_fin_enum {α : Type*} (s : Multiset α) {n : ℕ} (h : s.card = n) :
    ∃ f : Fin n → α, Multiset.map f Finset.univ.val = s := by
  subst h
  refine ⟨fun j => s.toList.get (Fin.cast (Multiset.length_toList s).symm j), ?_⟩
  rw [Fin.univ_val_map]
  conv_rhs => rw [← Multiset.coe_toList s, ← List.ofFn_get s.toList]
  congr 1
  exact (List.ofFn_congr (Multiset.length_toList s) _).symm

open ArithCoh.Jorgenson.Surface

universe u'' w''

variable {M : Type u''} [TopologicalSpace M] {S : FiniteHolAtlas M}
variable {κ : Type w''} [Fintype κ] [DecidableEq κ]
variable [CompactSpace M] [T2Space M] [PreconnectedSpace M]

namespace NondegChainMarking

variable {m : NondegChainMarking S κ} {p₀ : M}

open scoped Classical in
/-- The zero divisor of `θ(AJ(·) − e)` as a multiset (each zero with its vanishing order). -/
def zeroMultiset (e : κ → ℂ) (he : e ∈ m.goodSet p₀) : Multiset M :=
  ∑ q ∈ (finite_thetaZeros (m := m) (p₀ := p₀) e he).toFinset,
    (m.thetaPullbackOrderChain p₀ e q).toNat • {q}

theorem card_zeroMultiset (e : κ → ℂ) (he : e ∈ m.goodSet p₀) :
    (zeroMultiset e he).card = genus S := by
  classical
  have h := sum_thetaPullbackOrderChain_eq_genus (m := m) (p₀ := p₀) e he
  have hfin : ∀ q, m.thetaPullbackOrderChain p₀ e q =
      ((m.thetaPullbackOrderChain p₀ e q).toNat : ℕ∞) := fun q =>
    (ENat.coe_toNat (thetaPullbackOrderChain_ne_top e he q)).symm
  rw [Finset.sum_congr rfl fun q _ => hfin q] at h
  have h' : ∑ q ∈ (finite_thetaZeros (m := m) (p₀ := p₀) e he).toFinset,
      (m.thetaPullbackOrderChain p₀ e q).toNat = genus S := by exact_mod_cast h
  rw [← h', zeroMultiset, Multiset.card_sum]
  simp

/-- **The zero divisor** `D_e = P₁ + … + P_g` of `θ(AJ(·) − e)`, as a `g`-tuple. -/
def zeroDivisor (e : κ → ℂ) (he : e ∈ m.goodSet p₀) : Fin (genus S) → M :=
  (Multiset.exists_fin_enum _ (card_zeroMultiset e he)).choose

theorem map_zeroDivisor (e : κ → ℂ) (he : e ∈ m.goodSet p₀) :
    Multiset.map (zeroDivisor e he) Finset.univ.val = zeroMultiset e he :=
  (Multiset.exists_fin_enum _ (card_zeroMultiset e he)).choose_spec

open scoped Classical in
/-- **Each zero occurs in `D_e` with its vanishing order.** -/
theorem card_zeroDivisor_eq (e : κ → ℂ) (he : e ∈ m.goodSet p₀) (p : M) :
    ((Finset.univ.filter fun j => zeroDivisor e he j = p).card : ℕ∞) =
      m.thetaPullbackOrderChain p₀ e p := by
  have hc : (Finset.univ.filter fun j => zeroDivisor e he j = p).card =
      Multiset.count p (zeroMultiset e he) := by
    rw [← map_zeroDivisor e he, Multiset.count_map, Finset.card, Finset.filter_val]
    congr 1
    exact Multiset.filter_congr fun j _ => eq_comm
  rw [hc, zeroMultiset, Multiset.count_sum']
  simp only [Multiset.count_nsmul, Multiset.count_singleton]
  by_cases hp : p ∈ m.thetaZeros p₀ e
  · rw [Finset.sum_eq_single p (fun q _ hq => by simp [Ne.symm hq]) (fun h => absurd
      ((Set.Finite.mem_toFinset _).2 hp) h)]
    simp only [if_true, mul_one]
    exact ENat.coe_toNat (thetaPullbackOrderChain_ne_top e he p)
  · rw [Finset.sum_eq_zero fun q hq => by
      have : q ≠ p := fun h => hp (h ▸ (Set.Finite.mem_toFinset _).1 hq)
      simp [Ne.symm this]]
    exact ((thetaPullbackOrderChain_eq_zero_iff e p).2 hp).symm

end NondegChainMarking

end ArithCoh.Theta
