module

public import RequestProject.Theta.Surface.ChordLog

/-!
# Route D (N9): the logarithmic derivative of a nonvanishing `C^∞` function

For a nonvanishing function `u : M → ℂ` which is `C^∞` in every chart (`NonvanishingFn`), the
complex covector `L = du/u` (`Lc`), and the closed `C^∞` real form `(1/2π) Im (du/u)`
(`NonvanishingFn.argForm`), whose periods on closed chart chains are **integers**
(`argForm_chainPeriod_mem`). This is theta's `ChordLog` with `Fs` replaced by any `u`.
-/

@[expose] public noncomputable section

open Set Complex Filter
open scoped Topology ContDiff
open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
  ArithCoh.Jorgenson.Degeneration.Differentials

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.TowerDualForms

open ArithCoh.Theta ArithCoh.Theta.ChordLoop

universe u

variable {M : Type u} [TopologicalSpace M] {S : FiniteHolAtlas M}

variable (S) in
/-- A nonvanishing function, `C^∞` in every chart. -/
structure NonvanishingFn where
  u : M → ℂ
  smooth : ∀ (i : S.ι) {w : ℂ}, w ∈ (S.chart i).target → ContDiffAt ℝ ∞ (u ∘ (S.chart i).symm) w
  ne_zero : ∀ p, u p ≠ 0

namespace NonvanishingFn

variable (Γ : NonvanishingFn S)

/-- The chart representative `Fs ∘ φᵢ⁻¹`. -/
abbrev G (i : S.ι) : ℂ → ℂ := Γ.u ∘ (S.chart i).symm

theorem G_contDiffOn (i : S.ι) : ContDiffOn ℝ ∞ (Γ.G i) (S.chart i).target :=
  fun _ hw => (Γ.smooth i hw).contDiffWithinAt

/-- `L = dFs / Fs` in chart `i`. -/
def Lc (i : S.ι) (w : ℂ) : ℂ →L[ℝ] ℂ := (Γ.G i w)⁻¹ • fderiv ℝ (Γ.G i) w

theorem Lc_smooth (i : S.ι) : ContDiffOn ℝ ∞ (Γ.Lc i) (S.chart i).target := by
  have hd : ContDiffOn ℝ ∞ (fun w => fderiv ℝ (Γ.G i) w) (S.chart i).target :=
    (Γ.G_contDiffOn i).fderiv_of_isOpen (S.chart i).open_target (m := ∞) (by simp)
  have hinv : ContDiffOn ℝ ∞ (fun w => (Γ.G i w)⁻¹) (S.chart i).target :=
    (Γ.G_contDiffOn i).inv fun w _ => Γ.ne_zero _
  exact hinv.smul hd

theorem Lc_cocycle (i j : S.ι) {w : ℂ} (hw : w ∈ (transition S.chart i j).source) :
    Γ.Lc i w = (Γ.Lc j (transition S.chart i j w)).comp
      ((deriv (transition S.chart i j) w) • (1 : ℂ →L[ℝ] ℂ)) := by
  have hτ := transition_hasDerivAt S.chart S.holo i j hw
  have hτz : transition S.chart i j w ∈ (S.chart j).target :=
    ((transition S.chart i j).map_source hw).1
  have hp : (S.chart j).symm (transition S.chart i j w) = (S.chart i).symm w :=
    (S.chart j).left_inv hw.2
  have hfd : fderiv ℝ (Γ.G i) w = (fderiv ℝ (Γ.G j) (transition S.chart i j w)).comp
      ((deriv (transition S.chart i j) w) • (1 : ℂ →L[ℝ] ℂ)) := by
    have hev : Γ.G i =ᶠ[𝓝 w] Γ.G j ∘ transition S.chart i j := by
      filter_upwards [(transition S.chart i j).open_source.mem_nhds hw] with u hu
      have h2 : (S.chart i).symm u ∈ (S.chart j).source := hu.2
      change Γ.u ((S.chart i).symm u) = Γ.u ((S.chart j).symm ((S.chart j) ((S.chart i).symm u)))
      rw [(S.chart j).left_inv h2]
    rw [hev.fderiv_eq,
      ← fderiv_eq_deriv_smul_one' hτ.differentiableAt]
    exact fderiv_comp w ((Γ.smooth j hτz).differentiableAt (by simp))
      (hτ.differentiableAt.restrictScalars ℝ)
  rw [Lc, Lc, hfd, ContinuousLinearMap.smul_comp]
  simp only [G, Function.comp_apply, hp]

/-- Locally, `L = d log (Fs / Fs(z))`. -/
theorem Lc_eventuallyEq_fderiv_log (i : S.ι) {z : ℂ} (hz : z ∈ (S.chart i).target) :
    ∃ ℓ : ℂ → ℂ, ContDiffAt ℝ ∞ ℓ z ∧ Γ.Lc i =ᶠ[𝓝 z] fderiv ℝ ℓ := by
  set c := Γ.G i z
  have hc : c ≠ 0 := Γ.ne_zero _
  have hGc : ContinuousAt (Γ.G i) z := (Γ.smooth i hz).continuousAt
  have hq : ∀ᶠ w in 𝓝 z, Γ.G i w * c⁻¹ ∈ slitPlane := by
    have h1 : Γ.G i z * c⁻¹ ∈ slitPlane := by rw [mul_inv_cancel₀ hc]; exact one_mem_slitPlane
    exact (hGc.mul_const c⁻¹).eventually (isOpen_slitPlane.mem_nhds h1)
  have hnear : ∀ᶠ w in 𝓝 z, w ∈ (S.chart i).target ∧ Γ.G i w * c⁻¹ ∈ slitPlane :=
    ((S.chart i).open_target.eventually_mem hz).and hq
  refine ⟨fun w => Complex.log (Γ.G i w * c⁻¹), ?_, ?_⟩
  · have hq0 : Γ.G i z * c⁻¹ ∈ slitPlane := hq.self_of_nhds
    have hlog : ContDiffAt ℝ ∞ Complex.log (Γ.G i z * c⁻¹) :=
      ((analyticAt_clog hq0).contDiffAt).restrict_scalars ℝ
    exact hlog.comp z ((Γ.smooth i hz).mul contDiffAt_const)
  · have hev : ∀ᶠ w in 𝓝 z, ∀ᶠ u in 𝓝 w, u ∈ (S.chart i).target ∧ Γ.G i u * c⁻¹ ∈ slitPlane :=
      hnear.eventually_nhds
    filter_upwards [hev] with w hw
    have hw0 := hw.self_of_nhds
    have hGd : DifferentiableAt ℝ (Γ.G i) w := (Γ.smooth i hw0.1).differentiableAt (by simp)
    have hlog := ((hasStrictDerivAt_log hw0.2).hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp w
      (hGd.hasFDerivAt.mul_const c⁻¹)
    change Γ.Lc i w = fderiv ℝ (Complex.log ∘ fun y => Γ.G i y * c⁻¹) w
    rw [hlog.fderiv]
    refine ContinuousLinearMap.ext fun v => ?_
    have hG0 : Γ.G i w ≠ 0 := Γ.ne_zero _
    simp only [Lc, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul]
    field_simp

/-- The real and imaginary parts of a complex covector. -/
def reCov : (ℂ →L[ℝ] ℂ) →L[ℝ] (ℂ →L[ℝ] ℝ) := ContinuousLinearMap.compL ℝ ℂ ℂ ℝ reCLM

def imCov : (ℂ →L[ℝ] ℂ) →L[ℝ] (ℂ →L[ℝ] ℝ) := ContinuousLinearMap.compL ℝ ℂ ℂ ℝ imCLM

theorem cov_closed (q : ℂ →L[ℝ] ℝ) (i : S.ι) {z : ℂ}
    (hz : z ∈ (S.chart i).target) (v w : ℂ) :
    fderiv ℝ (fun w => ContinuousLinearMap.compL ℝ ℂ ℂ ℝ q (Γ.Lc i w)) z v w =
      fderiv ℝ (fun w => ContinuousLinearMap.compL ℝ ℂ ℂ ℝ q (Γ.Lc i w)) z w v := by
  set P := ContinuousLinearMap.compL ℝ ℂ ℂ ℝ q
  obtain ⟨ℓ, hℓ, hev⟩ := Γ.Lc_eventuallyEq_fderiv_log i hz
  have hLd : DifferentiableAt ℝ (Γ.Lc i) z :=
    ((Γ.Lc_smooth i).contDiffAt ((S.chart i).open_target.mem_nhds hz)).differentiableAt (by simp)
  have hP : HasFDerivAt (fun w => P (Γ.Lc i w)) (P.comp (fderiv ℝ (Γ.Lc i) z)) z :=
    P.hasFDerivAt.comp z hLd.hasFDerivAt
  rw [hP.fderiv, hev.fderiv_eq]
  have hsymm := hℓ.isSymmSndFDerivAt (by simp; exact (by decide : (2 : WithTop ℕ∞) ≤ ∞)) v w
  simp only [ContinuousLinearMap.comp_apply, P, ContinuousLinearMap.compL_apply]
  rw [hsymm]

/-- Along one chart segment, `exp ∫ L(γ') · Fs(start) = Fs(end)`. -/
theorem exp_integral_Lc (i : S.ι) {γ : ℝ → ℂ} (hγ : ContDiff ℝ 1 γ)
    (hmem : MapsTo γ (uIcc (0 : ℝ) 1) (S.chart i).target) :
    cexp (∫ t in (0 : ℝ)..1, Γ.Lc i (γ t) (deriv γ t)) * Γ.G i (γ 0) = Γ.G i (γ 1) := by
  set g : ℝ → ℂ := fun t => Γ.Lc i (γ t) (deriv γ t)
  set O : Set ℝ := γ ⁻¹' (S.chart i).target
  have hO : IsOpen O := (S.chart i).open_target.preimage hγ.continuous
  have hIO : uIcc (0 : ℝ) 1 ⊆ O := fun t ht => hmem ht
  have hgO : ContinuousOn g O :=
    (((Γ.Lc_smooth i).continuousOn).comp hγ.continuous.continuousOn fun t ht => ht).clm_apply
      (hγ.continuous_deriv le_rfl).continuousOn
  set Φ : ℝ → ℂ := fun t => ∫ s in (0 : ℝ)..t, g s
  have hΦ : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt Φ (g t) t := by
    intro t ht
    have hsub : uIcc (0 : ℝ) t ⊆ O := by
      refine Subset.trans ?_ hIO
      rw [uIcc_of_le zero_le_one] at ht ⊢
      rw [uIcc_of_le ht.1]
      exact Icc_subset_Icc le_rfl ht.2
    exact intervalIntegral.integral_hasDerivAt_right ((hgO.mono hsub).intervalIntegrable)
      (hgO.stronglyMeasurableAtFilter hO t (hIO ht)) (hgO.continuousAt (hO.mem_nhds (hIO ht)))
  have hGd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t => Γ.G i (γ t)) (Γ.G i (γ t) * g t) t := by
    intro t ht
    have hd := ((Γ.smooth i (hmem ht)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
      ((hγ.differentiable one_ne_zero t).hasDerivAt)
    convert hd using 1
    simp only [g, Lc, ContinuousLinearMap.smul_apply, smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ (show Γ.G i (γ t) ≠ 0 from Γ.ne_zero _), one_mul]
  have hh : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t => Γ.G i (γ t) * cexp (-Φ t)) 0 t := by
    intro t ht
    have := (hGd t ht).mul ((hΦ t ht).neg.cexp)
    convert this using 1
    ring
  have h0 := intervalIntegral.integral_eq_sub_of_hasDerivAt hh intervalIntegrable_const
  simp only [intervalIntegral.integral_zero] at h0
  have h1 : Γ.G i (γ 1) * cexp (-Φ 1) = Γ.G i (γ 0) * cexp (-Φ 0) := (sub_eq_zero.1 h0.symm)
  have hΦ0 : Φ 0 = 0 := intervalIntegral.integral_same
  rw [hΦ0, neg_zero, Complex.exp_zero, mul_one] at h1
  rw [← h1, mul_comm, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

/-- The complex period of `L` along a chart chain. -/
def Lperiod {m : ℕ} (C : ChartChain S m) : ℂ :=
  ∑ k, ∫ t in (0 : ℝ)..1, Γ.Lc (C.index k) (C.curve k t) (deriv (C.curve k) t)

/-- **Loop periods of `L` lie in `2πi ℤ`.** -/
theorem exp_Lperiod_loop (δ : ChartLoop S) : cexp (Γ.Lperiod δ.chain) = 1 := by
  set C := δ.chain
  have hseg := fun k => Γ.exp_integral_Lc (C.index k) (C.smooth k) (C.mem k)
  set A : M → ℂ := Γ.u
  have hA : ∀ k, cexp (∫ t in (0 : ℝ)..1, Γ.Lc (C.index k) (C.curve k t) (deriv (C.curve k) t)) =
      A ((S.chart (C.index k)).symm (C.curve k 1)) / A ((S.chart (C.index k)).symm (C.curve k 0)) :=
    fun k => by rw [eq_div_iff (Γ.ne_zero _)]; exact hseg k
  rw [Lperiod, Complex.exp_sum]
  simp only [hA]
  rw [Finset.prod_div_distrib, Fin.prod_univ_castSucc, Fin.prod_univ_succ (f := fun k =>
    A ((S.chart (C.index k)).symm (C.curve k 0)))]
  have hjoin : ∀ k : Fin δ.len, A ((S.chart (C.index k.castSucc)).symm (C.curve k.castSucc 1)) =
      A ((S.chart (C.index k.succ)).symm (C.curve k.succ 0)) := fun k => by rw [C.join k]
  have hclosed : A ((S.chart (C.index (Fin.last δ.len))).symm (C.curve (Fin.last δ.len) 1)) =
      A ((S.chart (C.index 0)).symm (C.curve 0 0)) := by
    have := δ.closed
    unfold ChartChain.finish ChartChain.start at this
    rw [this]
  simp only [hjoin, hclosed]
  have hne : A ((S.chart (C.index 0)).symm (C.curve 0 0)) *
      ∏ k : Fin δ.len, A ((S.chart (C.index k.succ)).symm (C.curve k.succ 0)) ≠ 0 :=
    mul_ne_zero (Γ.ne_zero _) (Finset.prod_ne_zero_iff.2 fun _ _ => Γ.ne_zero _)
  rw [mul_comm (∏ k : Fin δ.len, _), div_self hne]

/-- **The form `(1/2π) Im(du/u)`.** -/
def argForm : SmoothRealForm S where
  coeff i w := (2 * Real.pi)⁻¹ • imCov (Γ.Lc i w)
  smooth i := (imCov.contDiff.comp_contDiffOn (Γ.Lc_smooth i)).const_smul _
  cocycle i j w hw := by
    rw [Γ.Lc_cocycle i j hw]
    ext v
    simp [imCov]

theorem argForm_isClosedForm : Γ.argForm.IsClosedForm := by
  intro i z hz v w
  have hd : DifferentiableAt ℝ (fun w => imCov (Γ.Lc i w)) z :=
    ((imCov.contDiff.comp_contDiffOn (Γ.Lc_smooth i)).contDiffAt
      ((S.chart i).open_target.mem_nhds hz)).differentiableAt (by simp)
  change fderiv ℝ (fun w => (2 * Real.pi)⁻¹ • imCov (Γ.Lc i w)) z v w =
    fderiv ℝ (fun w => (2 * Real.pi)⁻¹ • imCov (Γ.Lc i w)) z w v
  rw [fderiv_fun_const_smul hd]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
  congr 1
  exact Γ.cov_closed imCLM i hz v w

theorem argForm_chainPeriod_eq (δ : ChartLoop S) :
    Γ.argForm.chainPeriod δ.chain = (2 * Real.pi)⁻¹ * (Γ.Lperiod δ.chain).im := by
  rw [SmoothRealForm.chainPeriod, Lperiod, Complex.im_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hint : IntervalIntegrable (fun t => Γ.Lc (δ.chain.index k) (δ.chain.curve k t)
      (deriv (δ.chain.curve k) t)) MeasureTheory.volume 0 1 :=
    ContinuousOn.intervalIntegrable ((((Γ.Lc_smooth _).continuousOn).comp
      (δ.chain.smooth k).continuous.continuousOn (δ.chain.mem k)).clm_apply
      ((δ.chain.smooth k).continuous_deriv le_rfl).continuousOn)
  rw [← imCLM_apply, ← imCLM.intervalIntegral_comp_comm hint, ← intervalIntegral.integral_const_mul]
  rfl

/-- **The periods of `(1/2π) Im(du/u)` on closed chart chains are integers.** -/
theorem argForm_chainPeriod_mem (δ : ChartLoop S) :
    ∃ n : ℤ, Γ.argForm.chainPeriod δ.chain = n := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 (Γ.exp_Lperiod_loop δ)
  refine ⟨n, ?_⟩
  rw [argForm_chainPeriod_eq, hn]
  have : (2 * Real.pi) ≠ 0 := by positivity
  simp [Complex.mul_im]
  field_simp

end NonvanishingFn

end ArithCoh.Jorgenson.Degeneration.TowerDualForms
