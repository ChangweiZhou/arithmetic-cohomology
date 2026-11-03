module

public import RequestProject.Faltings.Elliptic.ModularEta
public import RequestProject.Jorgenson.ForwardJacobiThetaNullEta
public import Mathlib.NumberTheory.ModularForms.LevelOne

/-!
# The discriminant `Δ = η²⁴` (roadmap rows E02 and E01, milestone M20a)

Faltings, p. 416: `Δ(τ) = η(τ)^24` is the unique (normalized) cusp form of weight 12 for
`SL(2, ℤ)`; `‖Δ‖(τ) = ‖η‖(τ)^24`; `‖η‖` and `‖Δ‖` are `SL(2, ℤ)`-invariant.

Main results:
* `faltingsEllipticDelta_eq`: `Δ(τ) = q · ∏_{n ≥ 1} (1 - qⁿ)^24`, `q = e^{2πiτ}`;
* `faltingsEllipticDelta_slash`: `Δ ∣[12] γ = Δ` for every `γ ∈ SL(2, ℤ)`;
* `faltingsEllipticDeltaCusp : CuspForm Γ(1) 12`;
* normalization `faltingsEllipticDelta_tendsto_div_q`: `Δ(τ)/q → 1` as `Im τ → ∞`
  (the first `q`-coefficient is `1`);
* uniqueness `faltingsEllipticCuspForm_eq_smul_delta` (every `f ∈ S₁₂(SL(2, ℤ))` is `c · Δ`) and
  `faltingsEllipticCuspForm_rank_eq_one` (`dim S₁₂ = 1`), via `f/Δ ∈ M₀(SL(2,ℤ))` and
  `ModularFormClass.levelOne_weight_zero_const`;
* `faltingsEllipticDeltaNorm_smul`, `faltingsEllipticEtaNorm_smul`: `SL(2, ℤ)`-invariance.
-/

@[expose] public noncomputable section

open Complex Filter Topology ModularForm CongruenceSubgroup Matrix
open UpperHalfPlane hiding I
open scoped Real MatrixGroups Manifold

namespace ArithCoh.Faltings.Elliptic

open ArithCoh.Jorgenson.ForwardJacobi

/-- `Δ(τ) = η(τ)^24`. -/
def faltingsEllipticDelta (τ : ℂ) : ℂ := ModularForm.eta τ ^ 24

/-- Faltings' `‖Δ‖(τ) = ‖η‖(τ)^24`. -/
def faltingsEllipticDeltaNorm (τ : ℂ) : ℝ := faltingsEllipticEtaNorm τ ^ 24

/-! ### The Euler product near `q = 0` -/

theorem faltingsElliptic_eulerE_zero : eulerE 0 = 1 := by
  unfold eulerE
  simp

theorem faltingsElliptic_continuousOn_eulerE :
    ContinuousOn eulerE (Metric.closedBall (0 : ℂ) (1 / 2)) := by
  have hu : Summable fun n : ℕ => ((1 : ℝ) / 2) ^ (n + 1) := by
    simpa [pow_succ] using
      (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_right
        (1 / 2 : ℝ)
  have hb : ∀ᶠ n : ℕ in atTop, ∀ x ∈ Metric.closedBall (0 : ℂ) (1 / 2),
      ‖-(x ^ (n + 1))‖ ≤ ((1 : ℝ) / 2) ^ (n + 1) := by
    refine Eventually.of_forall fun n x hx => ?_
    rw [norm_neg, norm_pow]
    have : ‖x‖ ≤ 1 / 2 := by simpa using hx
    exact pow_le_pow_left₀ (norm_nonneg _) this _
  have hP := Summable.hasProdUniformlyOn_nat_one_add (f := fun n (x : ℂ) => -(x ^ (n + 1)))
    (isCompact_closedBall 0 (1 / 2)) hu hb (fun n => by fun_prop)
  rw [hasProdUniformlyOn_iff_tendstoUniformlyOn] at hP
  have hc := hP.continuousOn (Eventually.of_forall fun s => by fun_prop).frequently
  refine hc.congr fun x _ => ?_
  simp [eulerE, sub_eq_add_neg]

theorem faltingsElliptic_tendsto_eulerE_zero : Tendsto eulerE (𝓝 0) (𝓝 1) := by
  have h := faltingsElliptic_continuousOn_eulerE.continuousAt
    (Metric.closedBall_mem_nhds 0 (by norm_num))
  rw [ContinuousAt, faltingsElliptic_eulerE_zero] at h
  exact h

/-! ### `Δ` as a function -/

theorem faltingsElliptic_qParam_one (τ : ℂ) :
    Function.Periodic.qParam 1 τ = cexp (2 * π * I * τ) := by
  simp [Function.Periodic.qParam]

/-- `Δ(τ) = q · ∏_{n ≥ 1}(1 - qⁿ)^24` with `q = e^{2πiτ}`. -/
theorem faltingsEllipticDelta_eq (τ : ℂ) :
    faltingsEllipticDelta τ = cexp (2 * π * I * τ) * eulerE (cexp (2 * π * I * τ)) ^ 24 := by
  rw [faltingsEllipticDelta, eta_eq_eulerE, mul_pow, ← Complex.exp_nat_mul]
  congr 2
  push_cast
  ring

theorem faltingsEllipticDelta_ne_zero {τ : ℂ} (hτ : 0 < τ.im) : faltingsEllipticDelta τ ≠ 0 :=
  pow_ne_zero _ (ModularForm.eta_ne_zero hτ)

theorem faltingsEllipticDelta_differentiableAt {τ : ℂ} (hτ : 0 < τ.im) :
    DifferentiableAt ℂ faltingsEllipticDelta τ :=
  (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hτ).pow 24

theorem faltingsEllipticDelta_add_one (τ : ℂ) :
    faltingsEllipticDelta (τ + 1) = faltingsEllipticDelta τ :=
  faltingsEllipticEta_add_one_pow24 τ

theorem faltingsEllipticDelta_neg_inv {τ : ℂ} (hτ : 0 < τ.im) :
    faltingsEllipticDelta (-1 / τ) = τ ^ 12 * faltingsEllipticDelta τ :=
  faltingsEllipticEta_neg_inv_pow24 hτ

/-- **Normalization**: `Δ(τ)/e^{2πiτ} → 1` as `Im τ → ∞`. -/
theorem faltingsEllipticDelta_tendsto_div_q :
    Tendsto (fun τ : ℍ => faltingsEllipticDelta τ / Function.Periodic.qParam 1 τ) atImInfty
      (𝓝 1) := by
  have hq := qParam_tendsto_atImInfty (h := 1) one_pos
  have h := ((faltingsElliptic_tendsto_eulerE_zero.comp hq).pow 24)
  rw [one_pow] at h
  refine h.congr fun τ => ?_
  simp only [Function.comp_apply]
  rw [faltingsEllipticDelta_eq, faltingsElliptic_qParam_one]
  have : cexp (2 * π * I * (τ : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  field_simp

theorem faltingsEllipticDelta_isZeroAtImInfty :
    IsZeroAtImInfty (fun τ : ℍ => faltingsEllipticDelta τ) := by
  have hq := qParam_tendsto_atImInfty (h := 1) one_pos
  have h := hq.mul ((faltingsElliptic_tendsto_eulerE_zero.comp hq).pow 24)
  rw [zero_mul] at h
  refine h.congr fun τ => ?_
  simp only [Function.comp_apply]
  rw [faltingsEllipticDelta_eq, faltingsElliptic_qParam_one]

/-! ### Modularity -/

theorem faltingsEllipticDelta_slash_S :
    (fun τ : ℍ => faltingsEllipticDelta τ) ∣[(12 : ℤ)] ModularGroup.S =
      fun τ : ℍ => faltingsEllipticDelta τ := by
  ext τ
  rw [SL_slash_apply, ModularGroup.denom_S, modular_S_smul]
  have hτ0 : (τ : ℂ) ≠ 0 := τ.ne_zero
  have hm : ((mk (-(τ : ℂ))⁻¹ τ.im_inv_neg_coe_pos : ℍ) : ℂ) = -1 / (τ : ℂ) := by
    simp [neg_div, inv_neg, one_div]
  rw [hm, faltingsEllipticDelta_neg_inv τ.im_pos, zpow_neg, mul_comm ((τ : ℂ) ^ 12),
    mul_assoc]
  rw [show ((τ : ℂ) ^ 12 * ((τ : ℂ) ^ (12 : ℤ))⁻¹) = 1 by
    rw [zpow_ofNat]; field_simp, mul_one]

theorem faltingsEllipticDelta_slash_T :
    (fun τ : ℍ => faltingsEllipticDelta τ) ∣[(12 : ℤ)] ModularGroup.T =
      fun τ : ℍ => faltingsEllipticDelta τ := by
  ext τ
  rw [SL_slash_apply, modular_T_smul]
  have hd : denom ModularGroup.T τ = 1 := by simp [ModularGroup.T, ModularGroup.denom_apply]
  rw [hd, one_zpow, mul_one]
  have : (((1 : ℝ) +ᵥ τ : ℍ) : ℂ) = (τ : ℂ) + 1 := by
    rw [coe_vadd]; push_cast; ring
  rw [this, faltingsEllipticDelta_add_one]

/-- `Δ ∣[12] γ = Δ` for all `γ ∈ SL(2, ℤ)`. -/
theorem faltingsEllipticDelta_slash (γ : SL(2, ℤ)) :
    (fun τ : ℍ => faltingsEllipticDelta τ) ∣[(12 : ℤ)] γ =
      fun τ : ℍ => faltingsEllipticDelta τ := by
  have : γ ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
    simp [SpecialLinearGroup.SL2Z_generators]
  induction this using Subgroup.closure_induction with
  | one => exact SlashAction.slash_one _ _
  | mem g hg =>
      rcases hg with h | h
      · rw [h]; exact faltingsEllipticDelta_slash_S
      · rw [Set.mem_singleton_iff] at h
        rw [h]; exact faltingsEllipticDelta_slash_T
  | mul g h _ _ ig ih => rw [SlashAction.slash_mul, ig, ih]
  | inv g _ ig =>
      calc (fun τ : ℍ => faltingsEllipticDelta τ) ∣[(12 : ℤ)] g⁻¹
          = ((fun τ : ℍ => faltingsEllipticDelta τ) ∣[(12 : ℤ)] g) ∣[(12 : ℤ)] g⁻¹ := by
            rw [ig]
        _ = _ := by rw [← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one]

theorem faltingsEllipticDelta_mdifferentiable :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun τ : ℍ => faltingsEllipticDelta τ) := by
  rw [mdifferentiable_iff]
  refine DifferentiableOn.congr (f := faltingsEllipticDelta)
    (fun z hz => (faltingsEllipticDelta_differentiableAt hz).differentiableWithinAt) ?_
  intro z hz
  simp [Function.comp_apply, ofComplex_apply_of_im_pos hz]

/-- **`Δ` is a cusp form of weight 12 for `SL(2, ℤ)`.** -/
def faltingsEllipticDeltaCusp : CuspForm Γ(1) 12 where
  toFun := fun τ : ℍ => faltingsEllipticDelta τ
  slash_action_eq' γ hγ := by
    obtain ⟨A, -, rfl⟩ := hγ
    exact faltingsEllipticDelta_slash A
  holo' := faltingsEllipticDelta_mdifferentiable
  zero_at_cusps' {c} hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
    intro γ _
    rw [faltingsEllipticDelta_slash γ]
    exact faltingsEllipticDelta_isZeroAtImInfty

@[simp]
theorem faltingsEllipticDeltaCusp_apply (τ : ℍ) :
    faltingsEllipticDeltaCusp τ = faltingsEllipticDelta τ := rfl

theorem faltingsEllipticDelta_smul (γ : SL(2, ℤ)) (τ : ℍ) :
    faltingsEllipticDelta ((γ • τ : ℍ) : ℂ) = denom γ τ ^ (12 : ℤ) * faltingsEllipticDelta τ :=
  SlashInvariantForm.slash_action_eqn_SL'' faltingsEllipticDeltaCusp (mem_Gamma_one γ) τ

/-! ### Uniqueness: `dim S₁₂(SL(2, ℤ)) = 1` -/

section Uniqueness

variable (f : CuspForm Γ(1) 12)

/-- `f/Δ` for a cusp form `f` of weight 12. -/
def faltingsEllipticCuspQuotientFun : ℍ → ℂ := fun τ => f τ / faltingsEllipticDelta τ

theorem faltingsEllipticCuspQuotient_smul (γ : SL(2, ℤ)) (τ : ℍ) :
    faltingsEllipticCuspQuotientFun f (γ • τ) = faltingsEllipticCuspQuotientFun f τ := by
  unfold faltingsEllipticCuspQuotientFun
  rw [SlashInvariantForm.slash_action_eqn_SL'' f (mem_Gamma_one γ) τ, faltingsEllipticDelta_smul,
    mul_div_mul_left _ _ (zpow_ne_zero _ (denom_ne_zero _ _))]

theorem faltingsEllipticCuspQuotient_slash (γ : SL(2, ℤ)) :
    faltingsEllipticCuspQuotientFun f ∣[(0 : ℤ)] γ = faltingsEllipticCuspQuotientFun f := by
  ext τ
  rw [SL_slash_apply, faltingsEllipticCuspQuotient_smul, neg_zero, zpow_zero, mul_one]

theorem faltingsEllipticCuspQuotient_mdifferentiable :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (faltingsEllipticCuspQuotientFun f) := by
  have hf := (mdifferentiable_iff).1 (CuspFormClass.holo f)
  rw [mdifferentiable_iff]
  refine DifferentiableOn.congr (f := fun z => (f ∘ ofComplex) z / faltingsEllipticDelta z)
    (hf.div (fun z hz => (faltingsEllipticDelta_differentiableAt hz).differentiableWithinAt)
      fun z hz => faltingsEllipticDelta_ne_zero hz) ?_
  intro z hz
  simp [faltingsEllipticCuspQuotientFun, Function.comp_apply, ofComplex_apply_of_im_pos hz]

theorem faltingsEllipticCuspQuotient_isBoundedAtImInfty :
    IsBoundedAtImInfty (faltingsEllipticCuspQuotientFun f) := by
  have hdec := CuspFormClass.exp_decay_atImInfty f one_pos
    ModularFormClass.one_mem_strictPeriods_SL2Z
  obtain ⟨C, hC⟩ := hdec.bound
  have hlim := faltingsEllipticDelta_tendsto_div_q
  have hev : ∀ᶠ τ : ℍ in atImInfty,
      ‖faltingsEllipticDelta τ / Function.Periodic.qParam 1 τ - 1‖ < 1 / 2 := by
    have := (tendsto_iff_norm_sub_tendsto_zero.1 hlim).eventually
      (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
    exact this
  refine Asymptotics.IsBigO.of_bound (2 * C) ?_
  filter_upwards [hC, hev] with τ h1 h2
  have hq0 : Function.Periodic.qParam 1 (τ : ℂ) ≠ 0 := Function.Periodic.qParam_ne_zero _
  have hqn : ‖Function.Periodic.qParam 1 (τ : ℂ)‖ = Real.exp (-2 * π * τ.im / 1) := by
    rw [Function.Periodic.norm_qParam]; simp
  have hD : ‖Function.Periodic.qParam 1 (τ : ℂ)‖ / 2 ≤ ‖faltingsEllipticDelta τ‖ := by
    have h3 : 1 / 2 ≤ ‖faltingsEllipticDelta τ / Function.Periodic.qParam 1 τ‖ := by
      have := norm_sub_norm_le (1 : ℂ)
        (1 - faltingsEllipticDelta τ / Function.Periodic.qParam 1 τ)
      rw [norm_sub_rev] at h2
      simp only [norm_one, sub_sub_cancel] at this
      linarith
    rw [norm_div] at h3
    have hpos : 0 < ‖Function.Periodic.qParam 1 (τ : ℂ)‖ := norm_pos_iff.2 hq0
    rw [le_div_iff₀ hpos] at h3
    linarith
  have hpos : 0 < ‖Function.Periodic.qParam 1 (τ : ℂ)‖ := norm_pos_iff.2 hq0
  have hDpos : 0 < ‖faltingsEllipticDelta τ‖ := by linarith
  have hexp : ‖Real.exp (-2 * π * τ.im / 1)‖ = ‖Function.Periodic.qParam 1 (τ : ℂ)‖ := by
    rw [hqn, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rw [hexp] at h1
  simp only [faltingsEllipticCuspQuotientFun, Pi.one_apply, norm_one, mul_one, norm_div]
  have hC0 : 0 ≤ C := by
    by_contra hneg
    push_neg at hneg
    have := (norm_nonneg (f τ)).trans h1
    nlinarith
  rw [div_le_iff₀ hDpos]
  nlinarith

/-- `f/Δ` as a modular form of weight 0 and level one. -/
def faltingsEllipticCuspQuotient : ModularForm Γ(1) 0 where
  toFun := faltingsEllipticCuspQuotientFun f
  slash_action_eq' γ hγ := by
    obtain ⟨A, -, rfl⟩ := hγ
    exact faltingsEllipticCuspQuotient_slash f A
  holo' := faltingsEllipticCuspQuotient_mdifferentiable f
  bdd_at_cusps' {c} hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    intro γ _
    rw [faltingsEllipticCuspQuotient_slash f γ]
    exact faltingsEllipticCuspQuotient_isBoundedAtImInfty f

/-- **Uniqueness**: every cusp form of weight 12 for `SL(2, ℤ)` is a multiple of `Δ`. -/
theorem faltingsEllipticCuspForm_eq_smul_delta :
    ∃ c : ℂ, f = c • faltingsEllipticDeltaCusp := by
  obtain ⟨c, hc⟩ := ModularFormClass.levelOne_weight_zero_const (faltingsEllipticCuspQuotient f)
  refine ⟨c, ?_⟩
  ext τ
  have h := congrFun hc τ
  change f τ / faltingsEllipticDelta τ = c at h
  rw [CuspForm.IsGLPos.smul_apply, faltingsEllipticDeltaCusp_apply, smul_eq_mul, ← h,
    div_mul_cancel₀ _ (faltingsEllipticDelta_ne_zero τ.im_pos)]

end Uniqueness

theorem faltingsEllipticDeltaCusp_ne_zero : faltingsEllipticDeltaCusp ≠ 0 := by
  intro h
  have := congrArg (fun g : CuspForm Γ(1) 12 => g UpperHalfPlane.I) h
  simp only [faltingsEllipticDeltaCusp_apply, CuspForm.zero_apply] at this
  exact faltingsEllipticDelta_ne_zero UpperHalfPlane.I.im_pos this

/-- **`dim S₁₂(SL(2, ℤ)) = 1`.** -/
theorem faltingsEllipticCuspForm_rank_eq_one : Module.rank ℂ (CuspForm Γ(1) 12) = 1 :=
  rank_eq_one faltingsEllipticDeltaCusp faltingsEllipticDeltaCusp_ne_zero fun g => by
    obtain ⟨c, hc⟩ := faltingsEllipticCuspForm_eq_smul_delta g
    exact ⟨c, hc.symm⟩

/-! ### `SL(2, ℤ)`-invariance of `‖Δ‖` and `‖η‖` -/

theorem faltingsEllipticDeltaNorm_eq {τ : ℂ} (hτ : 0 < τ.im) :
    faltingsEllipticDeltaNorm τ = τ.im ^ 6 * ‖faltingsEllipticDelta τ‖ := by
  rw [faltingsEllipticDeltaNorm, faltingsEllipticEtaNorm, faltingsEllipticDelta, mul_pow,
    norm_pow, ← Real.rpow_natCast (τ.im ^ (1 / 4 : ℝ)), ← Real.rpow_mul hτ.le]
  norm_num

theorem faltingsEllipticDeltaNorm_smul (γ : SL(2, ℤ)) (τ : ℍ) :
    faltingsEllipticDeltaNorm ((γ • τ : ℍ) : ℂ) = faltingsEllipticDeltaNorm τ := by
  rw [faltingsEllipticDeltaNorm_eq (γ • τ).im_pos, faltingsEllipticDeltaNorm_eq τ.im_pos,
    faltingsEllipticDelta_smul, norm_mul, norm_zpow]
  have him : ((γ • τ : ℍ) : ℂ).im = (τ : ℂ).im / Complex.normSq (denom γ τ) :=
    ModularGroup.im_smul_eq_div_normSq γ τ
  rw [him, Complex.normSq_eq_norm_sq]
  have hd : ‖denom γ τ‖ ≠ 0 := norm_ne_zero_iff.2 (denom_ne_zero _ _)
  field_simp

theorem faltingsEllipticEtaNorm_nonneg (τ : ℂ) (hτ : 0 ≤ τ.im) :
    0 ≤ faltingsEllipticEtaNorm τ :=
  mul_nonneg (Real.rpow_nonneg hτ _) (norm_nonneg _)

theorem faltingsEllipticEtaNorm_eq_rpow {τ : ℂ} (hτ : 0 ≤ τ.im) :
    faltingsEllipticEtaNorm τ = faltingsEllipticDeltaNorm τ ^ ((24 : ℕ)⁻¹ : ℝ) := by
  rw [faltingsEllipticDeltaNorm, Real.pow_rpow_inv_natCast (faltingsEllipticEtaNorm_nonneg τ hτ)
    (by norm_num)]

/-- **`‖η‖` is `SL(2, ℤ)`-invariant** (p. 416). -/
theorem faltingsEllipticEtaNorm_smul (γ : SL(2, ℤ)) (τ : ℍ) :
    faltingsEllipticEtaNorm ((γ • τ : ℍ) : ℂ) = faltingsEllipticEtaNorm τ := by
  rw [faltingsEllipticEtaNorm_eq_rpow (γ • τ).im_pos.le, faltingsEllipticEtaNorm_eq_rpow
    τ.im_pos.le, faltingsEllipticDeltaNorm_smul]

end ArithCoh.Faltings.Elliptic
