module

public import RequestProject.Jorgenson.Degeneration.PairZeroFibreMarking0Spin

/-!
# The eventual fibre marking `I₀` of the (2,1) pair: what is proved and what remains

Member 0 of `pairZeroSync pairZeroN₀` (`P¹`, `ι₀ = Empty`, crossing radius `r = 1/2`). The
`m`-th fibre has the real positive parameter `s_m = 1/(m + c + 1)` (`pzS`, `pz_param_value`).

**Proved.**
* `pz_hb`: eventually the Hermite slopes satisfy `b₀ + b₁ ≤ 3`, so (`pzBNew m hb`) the new
  B-loop `bNewLoop` is an embedded C¹ loop of the `m`-th fibre for all large `m`;
* `pzBNew_crossingPeriods`: the `crossing_periods` field;
* all old-cycle fields (`aE`, `bE`, `base_a/b`, `fay_a/b`) are vacuous (`mkEmptyInput`);
* the A-part of the characteristic identity (`charA_inr_eq_zero`, NS along the core);
* `pzBNew_spinQuadratic`: `q(bNew) = if tateDelta τ_m then 0 else 1`, hence
  `pzBNew_char_iff`: the characteristic identity of `I₀` for the input built on `pzBNew` holds
  **iff `tateDelta (pairZeroN₀.parameter m) = true`**.

**The reduction (main statement).** `pairZeroSyncFayCore_I₀Prop_of_tateDelta`: `I₀Prop` follows
from the three analytic single-pair conditions on `pzBNew` (`HoloAlt₁`, `InnerEq₁`,
`Generates₁`, eventually) together with `∀ᶠ m, tateDelta (pairZeroN₀.parameter m) = true`.

**Remaining obligations.**
1. `HoloAlt₁`, `InnerEq₁`, `Generates₁` for `(coreLoop, pzBNew m)` on Codex's fibre atlas
   (Riemann bilinear relations / area identity / generation for the Tate torus in Codex's
   charts — not on the branch).
2. `tateDelta (pairZeroN₀.parameter m) = true` eventually: `tateDelta τ` is `false` iff Codex's
   `neckSpinRoot τ := (IsAlgClosed.exists_pow_nat_eq (-τ) _).choose` equals the reference root
   `i·e^{log τ/2}`. This is a statement about an unspecified `Classical.choose` and is neither
   provable nor refutable from the definitions; for the loop `pzBNew` it is *equivalent* to the
   characteristic identity (`pzBNew_char_iff`).
-/

@[expose] public noncomputable section

open Set Filter Topology

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.PairZero

open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.Differentials
open ArithCoh.Jorgenson.Degeneration.Plumbing ArithCoh.Jorgenson.Degeneration.Plumbing.TatePlumbing
open ArithCoh.Jorgenson.Degeneration.Fay ArithCoh.Jorgenson.Degeneration.FibreMarking
open ArithCoh.Jorgenson.Degeneration.SpinGeometry ArithCoh.Jorgenson.ThetaBridge
open ArithCoh.Jorgenson.ForwardJorgensonM0v2

/-- The real parameter of the `m`-th member-0 fibre. -/
def pzS (m : ℕ) : ℝ := 1 / (((m + commonCutoff (nseedRegions pairZeroN₀) : ℕ) : ℝ) + 1)

theorem pzS_pos (m : ℕ) : 0 < pzS m := by unfold pzS; positivity

theorem pz_param_value (m : ℕ) : (pairZeroN₀.parameter m).value = (pzS m : ℂ) := by
  rw [nseed_parameter_value, parameterValue, pzS]
  push_cast
  rfl

theorem log_two_le_one : Real.log 2 ≤ 1 := by
  have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  linarith

theorem nL_half_le (m : ℕ) (hm : Real.exp 8 ≤ m) : nL (pzS m) (1 / 2) ≤ -6 := by
  set k : ℕ := m + commonCutoff (nseedRegions pairZeroN₀)
  have hk : (m : ℝ) ≤ k := by simp only [k]; push_cast; linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤
    (commonCutoff (nseedRegions pairZeroN₀) : ℝ))]
  have hk1 : Real.exp 8 < (k : ℝ) + 1 := by linarith
  have hlog : 8 < Real.log ((k : ℝ) + 1) := by
    rw [Real.lt_log_iff_exp_lt (by positivity)]; exact hk1
  have hS : Real.log (pzS m) = -Real.log ((k : ℝ) + 1) := by
    rw [pzS, Real.log_div (by norm_num) (by positivity), Real.log_one, zero_sub]
  have hhalf : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    rw [one_div, Real.log_inv]
  rw [nL, hS, hhalf]
  linarith [log_two_le_one]

theorem b_sum_half {s : ℝ} (hL : nL s (1 / 2) < 0) :
    b0 s (1 / 2) + b1 s (1 / 2) = -(255 / 16) / nL s (1 / 2) := by
  have hL' := hL.ne
  unfold b0 b1 v0
  field_simp
  ring

theorem pz_hb_of (m : ℕ) (hm : Real.exp 8 ≤ m) : b0 (pzS m) (1 / 2) + b1 (pzS m) (1 / 2) ≤ 3 := by
  have hL := nL_half_le m hm
  have hL0 : nL (pzS m) (1 / 2) < 0 := by linarith
  rw [b_sum_half hL0, div_le_iff_of_neg hL0]
  linarith

/-- **Eventually the new B-loop exists** (the Hermite slopes satisfy `b₀ + b₁ ≤ 3`). -/
theorem pz_hb : ∀ᶠ m in atTop, b0 (pzS m) (1 / 2) + b1 (pzS m) (1 / 2) ≤ 3 := by
  filter_upwards [eventually_ge_atTop ⌈Real.exp 8⌉₊] with m hm
  exact pz_hb_of m ((Nat.le_ceil _).trans (by exact_mod_cast hm))

/-- **The new B-loop of the `m`-th member-0 fibre.** -/
def pzBNew (m : ℕ) (hb : b0 (pzS m) (1 / 2) + b1 (pzS m) (1 / 2) ≤ 3) :
    ArithCoh.Theta.EmbeddedLoop (pzFib m) :=
  bNewLoop (pairZeroN₀.parameter m) (pz_param_value m) (pzS_pos m) (1 / 2) pairZero_hr₀
    pairZero_hr1₀ hb

/-- **`crossing_periods`** for `pzBNew`. -/
theorem pzBNew_crossingPeriods (m : ℕ) (hb : b0 (pzS m) (1 / 2) + b1 (pzS m) (1 / 2) ≤ 3) :
    CrossingPeriods tateP1_hcharts tateP1_he₁ tateP1_he₂ pairZeroN₀ pzP₀ m (pzBNew m hb) :=
  fun _ => bNewChain_integral (pairZeroN₀.parameter m) (pz_param_value m) (pzS_pos m) (1 / 2)
    pairZero_hr₀ pairZero_hr1₀ hb _

/-- **The spin quadratic form on `pzBNew`.** -/
theorem pzBNew_spinQuadratic (m : ℕ) (hb : b0 (pzS m) (1 / 2) + b1 (pzS m) (1 / 2) ≤ 3) :
    pzQ m (pzBNew m hb).toImmersedLoop =
      if tateDelta (pairZeroN₀.parameter m) then 0 else 1 :=
  bNewLoop_spinQuadratic (pairZeroN₀.parameter m) (pz_param_value m) (pzS_pos m) (1 / 2)
    pairZero_hr₀ pairZero_hr1₀ hb

/-- The fibre-marking input built on `pzBNew` from the three analytic conditions. -/
def pzInput (m : ℕ) (hb : b0 (pzS m) (1 / 2) + b1 (pzS m) (1 / 2) ≤ 3)
    (hα : HoloAlt₁ tateP1_hcharts tateP1_he₁ tateP1_he₂ pairZeroN₀ m (pzBNew m hb))
    (hβ : InnerEq₁ tateP1_hcharts tateP1_he₁ tateP1_he₂ pairZeroN₀ m (pzBNew m hb))
    (hγ : Generates₁ tateP1_hcharts tateP1_he₁ tateP1_he₂ pairZeroN₀ m (pzBNew m hb)) :
    PZInput m :=
  mkEmptyInput tateP1_hcharts tateP1_he₁ tateP1_he₂ pairZeroN₀ pzP₀ tateP1EmptyMarking m
    (pzBNew m hb) (pzBNew_crossingPeriods m hb) hα hβ hγ

/-- **For the input on `pzBNew`, the characteristic identity of `I₀` holds iff
`tateDelta (pairZeroN₀.parameter m) = true`.** -/
theorem pzBNew_char_iff (m : ℕ) (hb : b0 (pzS m) (1 / 2) + b1 (pzS m) (1 / 2) ≤ 3)
    (hα : HoloAlt₁ tateP1_hcharts tateP1_he₁ tateP1_he₂ pairZeroN₀ m (pzBNew m hb))
    (hβ : InnerEq₁ tateP1_hcharts tateP1_he₁ tateP1_he₂ pairZeroN₀ m (pzBNew m hb))
    (hγ : Generates₁ tateP1_hcharts tateP1_he₁ tateP1_he₂ pairZeroN₀ m (pzBNew m hb)) :
    ((pairZeroSync pairZeroN₀).pair.fibreα₀ =
        (fun j => ((((pzInput m hb hα hβ hγ).char (pairZeroSync pairZeroN₀).pair.Q₀).1 j).val :
          ℝ) / 2) ∧
      (pairZeroSync pairZeroN₀).pair.fibreβ₀ =
        (fun j => ((((pzInput m hb hα hβ hγ).char (pairZeroSync pairZeroN₀).pair.Q₀).2 j).val :
          ℝ) / 2)) ↔
      tateDelta (pairZeroN₀.parameter m) = true := by
  rw [fibreChar_iff]
  change pzQ m (pzBNew m hb).toImmersedLoop = 0 ↔ _
  rw [pzBNew_spinQuadratic]
  cases tateDelta (pairZeroN₀.parameter m) <;> simp

/-- **`I₀` from the remaining obligations.** The eventual fibre marking of the (2,1) pair exists
as soon as, for all large `m`, the new B-loop `pzBNew m` satisfies the single-pair Riemann
bilinear relations, the area identity and generation on the `m`-th Tate fibre, and Codex's neck
root of `τ_m` is the non-reference root (`tateDelta τ_m = true`). -/
theorem pairZeroSyncFayCore_I₀Prop_of_tateDelta
    (hα : ∀ᶠ m in atTop, ∀ hb : b0 (pzS m) (1 / 2) + b1 (pzS m) (1 / 2) ≤ 3,
      HoloAlt₁ tateP1_hcharts tateP1_he₁ tateP1_he₂ pairZeroN₀ m (pzBNew m hb))
    (hβ : ∀ᶠ m in atTop, ∀ hb : b0 (pzS m) (1 / 2) + b1 (pzS m) (1 / 2) ≤ 3,
      InnerEq₁ tateP1_hcharts tateP1_he₁ tateP1_he₂ pairZeroN₀ m (pzBNew m hb))
    (hγ : ∀ᶠ m in atTop, ∀ hb : b0 (pzS m) (1 / 2) + b1 (pzS m) (1 / 2) ≤ 3,
      Generates₁ tateP1_hcharts tateP1_he₁ tateP1_he₂ pairZeroN₀ m (pzBNew m hb))
    (hδ : ∀ᶠ m in atTop, tateDelta (pairZeroN₀.parameter m) = true) :
    pairZeroSyncFayCore.I₀Prop := by
  apply pairZeroSyncFayCore_I₀Prop_of
  filter_upwards [pz_hb, hα, hβ, hγ, hδ] with m hb ha hbe hg hd
  refine ⟨pzBNew m hb, pzBNew_crossingPeriods m hb, ha hb, hbe hb, hg hb, ?_⟩
  rw [pzBNew_spinQuadratic, hd]
  rfl

/-- **Conversely**, if `tateDelta τ_m = false` for infinitely many `m`, then no eventual
marking of `I₀` can use the new B-loop `pzBNew`: along those `m` its characteristic identity
fails. -/
theorem pzBNew_char_fails (m : ℕ) (hb : b0 (pzS m) (1 / 2) + b1 (pzS m) (1 / 2) ≤ 3)
    (hδ : tateDelta (pairZeroN₀.parameter m) = false) :
    pzQ m (pzBNew m hb).toImmersedLoop ≠ 0 := by
  rw [pzBNew_spinQuadratic, hδ]
  decide

end ArithCoh.Jorgenson.Degeneration.PairZero
