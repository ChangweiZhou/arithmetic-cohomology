module

public import RequestProject.Jorgenson.Degeneration.PairZeroFibreMarking1
public import RequestProject.Jorgenson.Degeneration.PairZeroFibreMarking1Spin
public import RequestProject.Jorgenson.Degeneration.PairZeroFibreMarking0Analytic

/-!
# The eventual fibre marking `I₁` of the (2,1) pair: what is proved and what remains

Member 1 of `pairZeroSync pairZeroN₀`: the marked flat torus (`b = 1`), plumbed to genus 2. The
`m`-th fibre has the real positive parameter `s_m = 1/(m + c₁ + 1)` (`pz1S`,
`pz1_param_value`).

**Proved.**
* all old-cycle fields: `aE = extALoop`, `bE = extBLoop` (chains literally Codex's `aChain`,
  `bChain`, forgetting to the base marking loops) — `base_a`, `base_b`, `fay_a`, `fay_b`
  (`PairZeroFibreMarking1`);
* `pz1_hb`: eventually the Hermite slope condition `β + β ≤ 3`, so (`pz1BNew m hb`) the new
  B-loop `b1Loop` (smooth crossing arc `g1 · hseg · g3` in the flat chart, then the
  reparametrized neck segment) is an embedded C¹ loop of the `m`-th fibre;
* `pz1BNew_crossingPeriods`: the `crossing_periods` field (Cauchy on two disks, segment
  splitting and reparametrization);
* the characteristic identity: the old part of `char` is `0` (`pz1_charOld`), NS along the core,
  and `pz1BNew_spinQuadratic : q(pz1BNew) = 0` (no periodic square-root lift).

**The reduction (main statement).** `pairZeroSyncFayCore_I₁Prop_of_analytic`: `I₁Prop` follows
from the three genus-2 analytic conditions on the explicit loops
`(pushLoop extALoop, pushLoop extBLoop)`, `(coreLoop, pz1BNew m hb)` of the `m`-th fibre:
`PZ1HoloAltB` (Riemann bilinear relation (α)), `PZ1InnerEqB` (area identity (β)),
`PZ1GeneratesB` (generation (γ)), each eventually in `m`.
-/

@[expose] public noncomputable section

open Set Filter Topology

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.PairZero

open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.Differentials
open ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.FayBaseTate ArithCoh.Jorgenson.Degeneration.Fay
open ArithCoh.Jorgenson.Degeneration.FibreMarking
open ArithCoh.Jorgenson.Degeneration.SpinGeometry ArithCoh.Jorgenson.ThetaBridge
open ArithCoh.Jorgenson.ForwardJorgensonM0v2

attribute [local instance] pzCS pzMan

/-- The real parameter of the `m`-th member-1 fibre. -/
def pz1S (m : ℕ) : ℝ := 1 / (((m + commonCutoff (nseedRegions pzN₁) : ℕ) : ℝ) + 1)

theorem pz1S_pos (m : ℕ) : 0 < pz1S m := by unfold pz1S; positivity

theorem pz1_param_value (m : ℕ) : (pzN₁.parameter m).value = (pz1S m : ℂ) := by
  rw [nseed_parameter_value, parameterValue, pz1S]
  push_cast
  rfl

theorem pz1Fib_eq (m : ℕ) : pz1Fib m = T1Fib (pzN₁.parameter m) := rfl

theorem nL_half_le_four (m : ℕ) (hm : Real.exp 6 ≤ m) : nL (pz1S m) (1 / 2) ≤ -4 := by
  set k : ℕ := m + commonCutoff (nseedRegions pzN₁)
  have hk : (m : ℝ) ≤ k := by simp only [k]; push_cast; linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤
    (commonCutoff (nseedRegions pzN₁) : ℝ))]
  have hk1 : Real.exp 6 < (k : ℝ) + 1 := by linarith
  have hlog : 6 < Real.log ((k : ℝ) + 1) := by
    rw [Real.lt_log_iff_exp_lt (by positivity)]; exact hk1
  have hS : Real.log (pz1S m) = -Real.log ((k : ℝ) + 1) := by
    rw [pz1S, Real.log_div (by norm_num) (by positivity), Real.log_one, zero_sub]
  have hhalf : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
  rw [nL, hS, hhalf]
  linarith [log_two_le_one]

theorem pz1_hb_of (m : ℕ) (hm : Real.exp 6 ≤ m) : bet (pz1S m) + bet (pz1S m) ≤ 3 := by
  have hL := nL_half_le_four m hm
  have hL0 : nL (pz1S m) (1 / 2) < 0 := by linarith
  unfold bet
  rw [← add_div, div_le_iff_of_neg hL0]
  linarith

/-- **Eventually the new B-loop exists** (the neck slopes satisfy `β + β ≤ 3`). -/
theorem pz1_hb : ∀ᶠ m in atTop, bet (pz1S m) + bet (pz1S m) ≤ 3 := by
  filter_upwards [eventually_ge_atTop ⌈Real.exp 6⌉₊] with m hm
  exact pz1_hb_of m ((Nat.le_ceil _).trans (by exact_mod_cast hm))

/-- **The new B-loop of the `m`-th member-1 fibre.** -/
def pz1BNew (m : ℕ) (hb : bet (pz1S m) + bet (pz1S m) ≤ 3) :
    ArithCoh.Theta.EmbeddedLoop (pz1Fib m) :=
  b1Loop (pzN₁.parameter m) (pz1_param_value m) (pz1S_pos m) hb

/-- **`crossing_periods`** for `pz1BNew`. -/
theorem pz1BNew_crossingPeriods (m : ℕ) (hb : bet (pz1S m) + bet (pz1S m) ≤ 3) :
    PZ1Crossing m (pz1BNew m hb) :=
  fun _ => b1Loop_integral (pzN₁.parameter m) (pz1_param_value m) (pz1S_pos m) hb _

/-- **The spin quadratic form on `pz1BNew` vanishes.** -/
theorem pz1BNew_spinQuadratic (m : ℕ) (hb : bet (pz1S m) + bet (pz1S m) ≤ 3) :
    pz1Q m (pz1BNew m hb).toImmersedLoop = 0 :=
  b1Loop_spinQuadratic (pzN₁.parameter m) (pz1_param_value m) (pz1S_pos m) hb

/-- **(α) on the `m`-th genus-2 fibre** for the explicit marking loops. -/
def PZ1HoloAltB (m : ℕ) : Prop :=
  ∀ hb : bet (pz1S m) + bet (pz1S m) ≤ 3, PZ1HoloAlt m (pz1BNew m hb)

/-- **(β) on the `m`-th genus-2 fibre** for the explicit marking loops. -/
def PZ1InnerEqB (m : ℕ) : Prop :=
  ∀ hb : bet (pz1S m) + bet (pz1S m) ≤ 3, PZ1InnerEq m (pz1BNew m hb)

/-- **(γ) on the `m`-th genus-2 fibre** for the explicit marking loops. -/
def PZ1GeneratesB (m : ℕ) : Prop :=
  ∀ hb : bet (pz1S m) + bet (pz1S m) ≤ 3, PZ1Generates m (pz1BNew m hb)

/-- The member-1 input built on `pz1BNew` from the three analytic conditions. -/
def pz1InputB (m : ℕ) (hb : bet (pz1S m) + bet (pz1S m) ≤ 3) (hα : PZ1HoloAlt m (pz1BNew m hb))
    (hβ : PZ1InnerEq m (pz1BNew m hb)) (hγ : PZ1Generates m (pz1BNew m hb)) : PZ1Input m :=
  pz1Input m (pz1BNew m hb) (pz1BNew_crossingPeriods m hb) hα hβ hγ

/-- **For the input on `pz1BNew`, the characteristic identity of `I₁` holds.** -/
theorem pz1InputB_char (m : ℕ) (hb : bet (pz1S m) + bet (pz1S m) ≤ 3)
    (hα : PZ1HoloAlt m (pz1BNew m hb)) (hβ : PZ1InnerEq m (pz1BNew m hb))
    (hγ : PZ1Generates m (pz1BNew m hb)) :
    (pairZeroSync pairZeroN₀).pair.fibreα₁ =
        (fun j => ((((pz1InputB m hb hα hβ hγ).char (pairZeroSync pairZeroN₀).pair.Q₁).1 j).val :
          ℝ) / 2) ∧
      (pairZeroSync pairZeroN₀).pair.fibreβ₁ =
        (fun j => ((((pz1InputB m hb hα hβ hγ).char (pairZeroSync pairZeroN₀).pair.Q₁).2 j).val :
          ℝ) / 2) :=
  (fibreChar₁_iff _).mpr (pz1BNew_spinQuadratic m hb)

/-- **`I₁` from the three genus-2 analytic conditions on the explicit loops.** The eventual
fibre marking of member 1 of the (2,1) pair exists as soon as, for all large `m`, the explicit
loops `pushLoop extALoop, pushLoop extBLoop, coreLoop, pz1BNew m` of the `m`-th plumbed torus
fibre satisfy the Riemann bilinear relation (α), the area identity (β) and generation (γ). -/
theorem pairZeroSyncFayCore_I₁Prop_of_analytic
    (hα : ∀ᶠ m in atTop, PZ1HoloAltB m) (hβ : ∀ᶠ m in atTop, PZ1InnerEqB m)
    (hγ : ∀ᶠ m in atTop, PZ1GeneratesB m) :
    pairZeroSyncFayCore.I₁Prop := by
  apply pairZeroSyncFayCore_I₁Prop_of
  filter_upwards [pz1_hb, hα, hβ, hγ] with m hb ha hbe hg
  exact ⟨pz1BNew m hb, pz1BNew_crossingPeriods m hb, ha hb, hbe hb, hg hb,
    pz1BNew_spinQuadratic m hb⟩

/-- **Both eventual fibre markings, hence the Fay data of the synchronized pair**, from the
genus-2 analytic conditions of member 1 (member 0 is unconditional). -/
theorem pairZeroSync_fay_of_analytic
    (hα : ∀ᶠ m in atTop, PZ1HoloAltB m) (hβ : ∀ᶠ m in atTop, PZ1InnerEqB m)
    (hγ : ∀ᶠ m in atTop, PZ1GeneratesB m) :
    pairZeroSyncFayCore.I₁Prop ∧ pairZeroSyncFayCore.I₀Prop :=
  ⟨pairZeroSyncFayCore_I₁Prop_of_analytic hα hβ hγ, pairZeroSyncFayCore_I₀Prop⟩

end ArithCoh.Jorgenson.Degeneration.PairZero
