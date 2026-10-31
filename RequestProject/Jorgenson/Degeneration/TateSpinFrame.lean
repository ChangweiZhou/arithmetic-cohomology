module

public import RequestProject.Jorgenson.Degeneration.TatePlumbingTorus
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinNeckTransition

/-!
# The flat spin frame `(dζ)^{1/2}` in the multiplicative coordinate `u`

On the Tate curve `ℂ*/q^ℤ ≅ ℂ/(ℤ + τ′ℤ)` (`ζ = Log u/(2πi)`) the flat torus spin frame
`(dζ_k)^{1/2}` of the character `(ε, δ) = (1, δ)` compares with `(du)^{1/2}` by a function that
we write explicitly in the torus chart `k` (lift `(x, y)`, `ζ_k = x + τ′y`):

  `frameCore τ δ k P u = exp(πi(x + δ y)) · exp(πi(τ′ − δ) · L(u))`,  `L(u) = log|u| / log|q|`.

* `frameCore_sq`: if `tateE u = P` (i.e. `u` is a multiplicative coordinate of `P`), then
  `frameCore² = u`. (Proof: `u = ex(x + τ′(y + n))` with `n ∈ ℤ`, so `L(u) = y + n`.)
* `frameCore_change`: across torus charts `k → l`, `frameCore` changes by exactly the character
  `charExp true δ (lift l − lift k) = (−1)^{m + δ n}` of `torusSpin true δ`. The A-period
  (`m`, the core circle of the neck) always gives `−1`: **NS along A**, forced by `√u`.
* `frameCore_mul_q`: `frameCore(q u) = frameCore(u) · exp(πi(τ′ − δ))` (the B-direction).

**The B-cycle sign (review G7).** Codex's neck root `ρ = neckSpinRoot τ` is the explicit
square root `−i · exp(Log τ / 2)` of `−τ`. The two roots are
`± neckRootRef τ`, `neckRootRef τ = 2i · exp(πiτ′) = i · exp(Log τ / 2)`. We set

  `tateDelta τ = false` if `ρ = neckRootRef τ`, `true` otherwise,

and `neckSpinRoot_eq`: `ρ = 2i · exp(πi(τ′ − δ))` in both cases. This is the parameter that
selects `torusSpin true (tateDelta τ)`. Since `ρ = −neckRootRef τ`, `tateDelta τ = true` for every
`τ` (`tateDelta_eq_true`).
-/

@[expose] public noncomputable section

open Set Topology Filter
open scoped Real

namespace ArithCoh.Jorgenson.Degeneration.Plumbing.TatePlumbing

open ArithCoh.Archimedean.AtlasPort.PaperJ.Torus

/-! ### The real `log|u| / log|q|` -/

theorem log_norm_tateQ (τ : Parameter) : Real.log ‖tateQ τ‖ = -2 * π * tateB τ := by
  rw [← exp_tatePeriod, Complex.norm_exp, Real.log_exp, tatePeriod_eq]
  simp

theorem log_norm_tateQ_ne_zero (τ : Parameter) : Real.log ‖tateQ τ‖ ≠ 0 := by
  rw [log_norm_tateQ]
  have := tateB_pos τ
  have := Real.pi_pos
  intro h
  nlinarith

/-- `L(u) = log|u| / log|q|`. -/
def tateL (τ : Parameter) (u : ℂ) : ℝ := Real.log ‖u‖ / Real.log ‖tateQ τ‖

theorem tateL_mul_q (τ : Parameter) {u : ℂ} (hu : u ≠ 0) :
    tateL τ (tateQ τ * u) = tateL τ u + 1 := by
  have hq := log_norm_tateQ_ne_zero τ
  rw [tateL, tateL, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr (tateQ_ne_zero τ))
    (norm_ne_zero_iff.mpr hu)]
  field_simp
  ring

theorem tateL_continuousAt (τ : Parameter) {u : ℂ} (hu : u ≠ 0) : ContinuousAt (tateL τ) u := by
  unfold tateL
  exact ((Real.continuousAt_log (norm_ne_zero_iff.mpr hu)).comp continuous_norm.continuousAt).div_const _

/-! ### The frame function -/

/-- `exp(πi(x + δy)) · exp(πi(τ′ − δ) L(u))` with `(x, y) = lift k P`. -/
def frameCore (τ : Parameter) (δ : Bool) (k : Bool × Bool) (P : FlatTorus) (u : ℂ) : ℂ :=
  Complex.exp (π * Complex.I * (((lift k P).1 + bit δ * (lift k P).2 : ℝ) : ℂ)) *
    Complex.exp (π * Complex.I * (tatePeriod τ - (bit δ : ℂ)) * (tateL τ u : ℂ))

theorem frameCore_ne_zero (τ : Parameter) (δ : Bool) (k : Bool × Bool) (P : FlatTorus) (u : ℂ) :
    frameCore τ δ k P u ≠ 0 :=
  mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)

theorem bit_mul_int_exp (δ : Bool) (n : ℤ) :
    Complex.exp (2 * π * Complex.I * ((bit δ : ℂ) * (n : ℂ))) = 1 := by
  have : 2 * π * Complex.I * ((bit δ : ℂ) * (n : ℂ)) =
      (((if δ then n else 0 : ℤ)) : ℂ) * (2 * π * Complex.I) := by
    cases δ
    · simp [bit]
    · simp [bit]; ring
  rw [this, Complex.exp_int_mul_two_pi_mul_I]

/-- The algebraic core of `frameCore_sq`. -/
theorem frameCore_sq_of (τ : Parameter) (δ : Bool) (k : Bool × Bool) (P : FlatTorus) {u : ℂ}
    (n : ℤ) (hu : u = ex ((lift k P).1 + tatePeriod τ * ((lift k P).2 + n))) :
    frameCore τ δ k P u ^ 2 = u := by
  set x := (lift k P).1
  set y := (lift k P).2
  have hL : tateL τ u = y + n := by
    have hq := log_norm_tateQ_ne_zero τ
    rw [tateL, hu, ex, Complex.norm_exp, Real.log_exp, log_norm_tateQ, tatePeriod_eq]
    have hb := (tateB_pos τ).ne'
    have hπ := Real.pi_pos.ne'
    simp
    field_simp
  rw [frameCore, hL, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add, hu,
    ex]
  have h1 := bit_mul_int_exp δ n
  have key : ((2 : ℕ) : ℂ) * (π * Complex.I * (((x + bit δ * y : ℝ)) : ℂ)) +
      ((2 : ℕ) : ℂ) * (π * Complex.I * (tatePeriod τ - (bit δ : ℂ)) * (((y + n : ℝ)) : ℂ)) =
      2 * π * Complex.I * ((x : ℂ) + tatePeriod τ * ((y : ℂ) + (n : ℂ))) +
        -(2 * π * Complex.I * ((bit δ : ℂ) * (n : ℂ))) := by
    push_cast
    ring
  rw [key, Complex.exp_add, Complex.exp_neg, h1, inv_one, mul_one]

/-- **`frameCore² = u`** whenever `u` is a multiplicative coordinate of `P`. -/
theorem frameCore_sq (τ : Parameter) (δ : Bool) (k : Bool × Bool) {P : FlatTorus} {u : ℂ}
    (hP : P ∈ (torusChart (tateA τ) (tateB τ) (tateB_pos τ) k).source) (hu : u ≠ 0)
    (hE : tateE τ u = P) : frameCore τ δ k P u ^ 2 = u := by
  set ζ := torusChart (tateA τ) (tateB τ) (tateB_pos τ) k P
  have hζ : torusProj τ ζ = P := by
    rw [← torusChart_symm_eq τ k]
    exact (torusChart (tateA τ) (tateB τ) (tateB_pos τ) k).left_inv hP
  have h : torusProj τ ζ = torusProj τ (Complex.log u / (2 * π * Complex.I)) := by
    rw [hζ, ← hE]
    rfl
  obtain ⟨m, n, hmn⟩ := torusProj_eq_iff τ h
  refine frameCore_sq_of τ δ k P n ?_
  have h2 := congrArg ex hmn
  rw [ex_log_div u hu] at h2
  rw [h2, tateCoord_int, show ζ = tateCoord τ (lift k P) from rfl, coordHomeo_apply,
    ← tatePeriod_eq, ex, ex]
  have : 2 * π * Complex.I * ((lift k P).1 + tatePeriod τ * (lift k P).2 +
      ((m : ℂ) + (n : ℂ) * tatePeriod τ)) =
      (m : ℂ) * (2 * π * Complex.I) +
        2 * π * Complex.I * ((lift k P).1 + tatePeriod τ * ((lift k P).2 + n)) := by ring
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]

/-- **Chart change = the character of `torusSpin true δ`.** -/
theorem frameCore_change (τ : Parameter) (δ : Bool) (k l : Bool × Bool) (P : FlatTorus) (u : ℂ) :
    frameCore τ δ l P u = charExp true δ (lift l P - lift k P) * frameCore τ δ k P u := by
  have hb : bit true = 1 := rfl
  simp only [frameCore, charExp, hb, ← Complex.exp_add]
  congr 1
  simp only [Prod.fst_sub, Prod.snd_sub]
  push_cast
  ring

/-- The B-direction: `u ↦ q u` multiplies by `exp(πi(τ′ − δ))`. -/
theorem frameCore_mul_q (τ : Parameter) (δ : Bool) (k : Bool × Bool) (P : FlatTorus) {u : ℂ}
    (hu : u ≠ 0) :
    frameCore τ δ k P (tateQ τ * u) =
      frameCore τ δ k P u * Complex.exp (π * Complex.I * (tatePeriod τ - (bit δ : ℂ))) := by
  simp only [frameCore, tateL_mul_q τ hu, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem frameCore_continuousOn (τ : Parameter) (δ : Bool) (k : Bool × Bool) {Y : Type*}
    [TopologicalSpace Y] {F : Y → FlatTorus} {U : Y → ℂ} {s : Set Y} (hF : ContinuousOn F s)
    (hFs : MapsTo F s (torusChart (tateA τ) (tateB τ) (tateB_pos τ) k).source)
    (hU : ContinuousOn U s) (hU0 : ∀ y ∈ s, U y ≠ 0) :
    ContinuousOn (fun y => frameCore τ δ k (F y) (U y)) s := by
  have hl : ContinuousOn (fun y => lift k (F y)) s :=
    (lift_continuousOn (tateA τ) (tateB τ) (tateB_pos τ) k).comp hF hFs
  have hL : ContinuousOn (fun y => tateL τ (U y)) s := fun y hy =>
    (tateL_continuousAt τ (hU0 y hy)).comp_continuousWithinAt (hU y hy)
  unfold frameCore
  apply ContinuousOn.mul
  · apply Complex.continuous_exp.comp_continuousOn
    apply continuousOn_const.mul
    apply Complex.continuous_ofReal.comp_continuousOn
    exact (continuous_fst.comp_continuousOn hl).add
      (continuousOn_const.mul (continuous_snd.comp_continuousOn hl))
  · apply Complex.continuous_exp.comp_continuousOn
    exact continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hL)

/-! ### Constants -/

/-- `C_n = (1 + i)√π`, `C_n² = 2πi` (neck: `dz₁/dζ = 2πi z₁`). -/
def neckFrameConst : ℂ := (1 + Complex.I) * (Real.sqrt π : ℂ)

theorem neckFrameConst_sq : neckFrameConst ^ 2 = 2 * π * Complex.I := by
  rw [neckFrameConst, mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
  ring_nf
  rw [Complex.I_sq]
  ring_nf

theorem neckFrameConst_ne_zero : neckFrameConst ≠ 0 := by
  intro h
  have := neckFrameConst_sq
  rw [h, zero_pow two_ne_zero] at this
  have h2 : (2 * π * Complex.I : ℂ) ≠ 0 := two_pi_I_ne_zero
  exact h2 this.symm

/-- `C_e = C_n / √2`, `C_e² = πi` (exterior: `dz/dζ = 2πi z = πi u`, `u = 2z`). -/
def extFrameConst : ℂ := neckFrameConst / (Real.sqrt 2 : ℂ)

theorem sqrt_two_ne_zero_complex : (Real.sqrt 2 : ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'

theorem sqrt_two_sq_complex : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem extFrameConst_sq : extFrameConst ^ 2 = π * Complex.I := by
  rw [extFrameConst, div_pow, neckFrameConst_sq, sqrt_two_sq_complex]
  ring

/-! ### The neck root and the B-sign `tateDelta` -/

/-- The reference root `2i · exp(πiτ′)` of `−τ`. -/
def neckRootRef (τ : Parameter) : ℂ := 2 * Complex.I * Complex.exp (π * Complex.I * tatePeriod τ)

theorem exp_pi_I_tatePeriod_sq (τ : Parameter) :
    Complex.exp (π * Complex.I * tatePeriod τ) ^ 2 = tateQ τ := by
  rw [← Complex.exp_nat_mul, ← exp_tatePeriod]
  congr 1
  push_cast
  ring

theorem neckRootRef_sq (τ : Parameter) : neckRootRef τ ^ 2 = -τ.value := by
  rw [neckRootRef, mul_pow, exp_pi_I_tatePeriod_sq, mul_pow, Complex.I_sq, tateQ]
  ring

/-- `neckRootRef τ = i · exp(Log τ / 2)`. -/
theorem neckRootRef_eq (τ : Parameter) :
    neckRootRef τ = Complex.I * Complex.exp (Complex.log τ.value / 2) := by
  rw [neckRootRef]
  have h : π * Complex.I * tatePeriod τ = Complex.log τ.value / 2 - (Real.log 2 : ℂ) := by
    rw [tatePeriod, show (Real.log 4 : ℂ) = 2 * (Real.log 2 : ℂ) by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring]
    field_simp [two_pi_I_ne_zero]
  rw [h, Complex.exp_sub, ← Complex.ofReal_exp, Real.exp_log (by norm_num)]
  push_cast
  field_simp

open Classical in
/-- **The B-cycle sign.** `false` iff Codex's chosen root is the reference root. -/
def tateDelta (τ : Parameter) : Bool := !decide (neckSpinRoot τ = neckRootRef τ)

theorem neckSpinRoot_eq_or (τ : Parameter) :
    neckSpinRoot τ = neckRootRef τ ∨ neckSpinRoot τ = -neckRootRef τ := by
  have h : neckSpinRoot τ ^ 2 = neckRootRef τ ^ 2 := by
    rw [neckSpinRoot_square, neckRootRef_sq]
  exact sq_eq_sq_iff_eq_or_eq_neg.mp h

theorem tateDelta_false_iff (τ : Parameter) :
    tateDelta τ = false ↔ neckSpinRoot τ = neckRootRef τ := by
  classical
  simp [tateDelta]

theorem neckRootRef_ne_zero (τ : Parameter) : neckRootRef τ ≠ 0 := by
  intro h
  have := neckRootRef_sq τ
  rw [h, zero_pow two_ne_zero] at this
  exact τ.nonzero (neg_eq_zero.mp this.symm)

theorem tateDelta_true_iff (τ : Parameter) :
    tateDelta τ = true ↔ neckSpinRoot τ = -neckRootRef τ := by
  classical
  have hne := neckRootRef_ne_zero τ
  have h1 : tateDelta τ = true ↔ neckSpinRoot τ ≠ neckRootRef τ := by simp [tateDelta]
  rw [h1]
  constructor
  · intro h
    exact (neckSpinRoot_eq_or τ).resolve_left h
  · intro h h'
    apply hne
    have : neckRootRef τ = -neckRootRef τ := h'.symm.trans h
    linear_combination this / 2

/-- **`ρ = 2i · exp(πi(τ′ − δ))`** with `δ = tateDelta τ`. -/
theorem neckSpinRoot_eq (τ : Parameter) :
    neckSpinRoot τ = 2 * Complex.I *
      Complex.exp (π * Complex.I * (tatePeriod τ - (bit (tateDelta τ) : ℂ))) := by
  cases hδ : tateDelta τ
  · rw [(tateDelta_false_iff τ).mp hδ, neckRootRef]
    simp [bit]
  · rw [(tateDelta_true_iff τ).mp hδ, neckRootRef]
    simp only [bit, if_true, Complex.ofReal_one]
    rw [mul_sub, Complex.exp_sub, mul_one, Complex.exp_pi_mul_I]
    ring

/-- The neck root is the negative of the reference root. -/
theorem neckSpinRoot_eq_neg_neckRootRef (τ : Parameter) : neckSpinRoot τ = -neckRootRef τ := by
  rw [neckRootRef_eq, neckSpinRoot]

/-- **The B-cycle sign is `true` for every parameter** (the neck root is pinned to
`−i · exp(Log τ / 2) = −neckRootRef τ`). -/
theorem tateDelta_eq_true (τ : Parameter) : tateDelta τ = true :=
  (tateDelta_true_iff τ).mpr (neckSpinRoot_eq_neg_neckRootRef τ)

end ArithCoh.Jorgenson.Degeneration.Plumbing.TatePlumbing
