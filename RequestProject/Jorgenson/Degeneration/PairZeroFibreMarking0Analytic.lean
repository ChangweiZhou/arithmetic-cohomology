module

public import RequestProject.Jorgenson.Degeneration.PairZeroFibreMarking0AnalyticArea

/-!
# The analytic fields of `I₀`, and `I₀` itself

For a real positive parameter `τ = s` and the new B-loop `bNewLoop`, with
`A = ∫_{core} ·`, `B = ∫_{bNew} ·`, every holomorphic form is `f = c_f dζ`
(`tFib_holForm_eq_smul`), `A dζ = 1` (`chainIntegral_tDZ_core`), `B dζ = τ′ + m₀`
(`chainIntegral_tDZ_bNew`), every closed chain period of `dζ` is `m + n τ′`
(`chainIntegral_tDZ_mem`) and `⟨dζ, dζ⟩ = Im τ′` (`tDZ_formInner`). Hence:

* `tFib_holoAlt₁`: `A f · B g − B f · A g = 0`;
* `tFib_innerEq₁`: `⟨f, g⟩ = (i/2)(A f · conj B g − B f · conj A g)`;
* `tFib_generates₁`: every closed chain period is `p A + q B` with `p q : ℤ`;
* **`pairZeroSyncFayCore_I₀Prop : pairZeroSyncFayCore.I₀Prop`** (with `tateDelta_eq_true`).
-/

@[expose] public noncomputable section

open Set Filter Topology
open scoped ComplexConjugate

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.PairZero

open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.Differentials
open ArithCoh.Jorgenson.Degeneration.Plumbing ArithCoh.Jorgenson.Degeneration.Plumbing.TatePlumbing
open ArithCoh.Jorgenson.Degeneration.Fay ArithCoh.Jorgenson.Degeneration.FibreMarking
open ArithCoh.Jorgenson.ForwardJorgensonM0v2

section Tate

variable (τ : Parameter) {s : ℝ} (hs : τ.value = (s : ℂ)) (hs0 : 0 < s) (r : ℝ) (hr : 1 / 4 < r)
  (hr1 : r < 1) (hb : b0 s r + b1 s r ≤ 3)

theorem chainIntegral_smul_tDZ (γ : ArithCoh.Theta.ChartLoop (tFib τ))
    (f : ArithCoh.Theta.holForms (tFib τ)) :
    ArithCoh.Theta.chainIntegral _ γ f =
      tFormConst τ f * ArithCoh.Theta.chainIntegral _ γ (tDZ τ) := by
  conv_lhs => rw [tFib_holForm_eq_smul τ f]
  rw [map_smul, smul_eq_mul]

theorem tCore_apply (f : ArithCoh.Theta.holForms (tFib τ)) :
    ArithCoh.Theta.chainIntegral _ (tCore τ).toChartLoop f = tFormConst τ f := by
  rw [chainIntegral_smul_tDZ, chainIntegral_tDZ_core, mul_one]

include hs hs0 hr hr1 in
/-- **(α) for `(core, bNew)` on the Tate fibre.** -/
theorem tFib_holoAlt₁ (f g : ArithCoh.Theta.holForms (tFib τ)) :
    ArithCoh.Theta.chainIntegral _ (tCore τ).toChartLoop f *
        ArithCoh.Theta.chainIntegral _ (bNewLoop τ hs hs0 r hr hr1 hb).toChartLoop g -
      ArithCoh.Theta.chainIntegral _ (bNewLoop τ hs hs0 r hr hr1 hb).toChartLoop f *
        ArithCoh.Theta.chainIntegral _ (tCore τ).toChartLoop g = 0 := by
  rw [tCore_apply, tCore_apply, chainIntegral_smul_tDZ τ _ g, chainIntegral_smul_tDZ τ _ f]
  ring

include hs hs0 hr hr1 in
/-- **(β) for `(core, bNew)` on the Tate fibre.** -/
theorem tFib_innerEq₁ (P : ArithCoh.Theta.ChartPartition (tFib τ))
    (f g : ArithCoh.Theta.holForms (tFib τ)) :
    ArithCoh.Theta.formInner _ P f g = (Complex.I / 2) *
      (ArithCoh.Theta.chainIntegral _ (tCore τ).toChartLoop f *
          conj (ArithCoh.Theta.chainIntegral _ (bNewLoop τ hs hs0 r hr hr1 hb).toChartLoop g) -
        ArithCoh.Theta.chainIntegral _ (bNewLoop τ hs hs0 r hr hr1 hb).toChartLoop f *
          conj (ArithCoh.Theta.chainIntegral _ (tCore τ).toChartLoop g)) := by
  obtain ⟨m₀, hm₀⟩ := chainIntegral_tDZ_bNew τ hs hs0 r hr hr1 hb
  rw [tCore_apply, tCore_apply, chainIntegral_smul_tDZ τ _ g, chainIntegral_smul_tDZ τ _ f, hm₀]
  conv_lhs => rw [tFib_holForm_eq_smul τ f, tFib_holForm_eq_smul τ g]
  rw [formInner_smul_smul, tDZ_formInner]
  have hB : tatePeriod τ + (m₀ : ℂ) =
      ((tateA τ + m₀ : ℝ) : ℂ) + (tateB τ : ℂ) * Complex.I := by
    rw [tatePeriod_eq]; push_cast; ring
  rw [hB, map_mul, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
    Complex.conj_I]
  linear_combination (tFormConst τ f * conj (tFormConst τ g) * (tateB τ : ℂ)) * Complex.I_sq

include hs hs0 hr hr1 in
/-- **(γ) for `(core, bNew)` on the Tate fibre.** -/
theorem tFib_generates₁ (γ : ArithCoh.Theta.ChartLoop (tFib τ)) :
    ∃ p q : ℤ, ∀ f : ArithCoh.Theta.holForms (tFib τ),
      ArithCoh.Theta.chainIntegral _ γ f =
        (p : ℂ) * ArithCoh.Theta.chainIntegral _ (tCore τ).toChartLoop f +
          (q : ℂ) * ArithCoh.Theta.chainIntegral _ (bNewLoop τ hs hs0 r hr hr1 hb).toChartLoop f := by
  obtain ⟨m₀, hm₀⟩ := chainIntegral_tDZ_bNew τ hs hs0 r hr hr1 hb
  obtain ⟨m, n, hmn⟩ := chainIntegral_tDZ_mem τ γ
  refine ⟨m - n * m₀, n, fun f => ?_⟩
  rw [tCore_apply, chainIntegral_smul_tDZ τ γ f, chainIntegral_smul_tDZ τ _ f, hm₀, hmn]
  push_cast
  ring

end Tate

/-! ### The (2,1) pair -/

/-- **`HoloAlt₁` for `pzBNew`.** -/
theorem pzBNew_holoAlt₁ (m : ℕ) (hb : b0 (pzS m) (1 / 2) + b1 (pzS m) (1 / 2) ≤ 3) :
    HoloAlt₁ tateP1_hcharts tateP1_he₁ tateP1_he₂ pairZeroN₀ m (pzBNew m hb) :=
  tFib_holoAlt₁ (pairZeroN₀.parameter m) (pz_param_value m) (pzS_pos m) (1 / 2) pairZero_hr₀
    pairZero_hr1₀ hb

/-- **`InnerEq₁` for `pzBNew`.** -/
theorem pzBNew_innerEq₁ (m : ℕ) (hb : b0 (pzS m) (1 / 2) + b1 (pzS m) (1 / 2) ≤ 3) :
    InnerEq₁ tateP1_hcharts tateP1_he₁ tateP1_he₂ pairZeroN₀ m (pzBNew m hb) :=
  tFib_innerEq₁ (pairZeroN₀.parameter m) (pz_param_value m) (pzS_pos m) (1 / 2) pairZero_hr₀
    pairZero_hr1₀ hb

/-- **`Generates₁` for `pzBNew`.** -/
theorem pzBNew_generates₁ (m : ℕ) (hb : b0 (pzS m) (1 / 2) + b1 (pzS m) (1 / 2) ≤ 3) :
    Generates₁ tateP1_hcharts tateP1_he₁ tateP1_he₂ pairZeroN₀ m (pzBNew m hb) :=
  tFib_generates₁ (pairZeroN₀.parameter m) (pz_param_value m) (pzS_pos m) (1 / 2) pairZero_hr₀
    pairZero_hr1₀ hb

/-- **The eventual fibre marking `I₀` of the (2,1) pair exists.** -/
theorem pairZeroSyncFayCore_I₀Prop : pairZeroSyncFayCore.I₀Prop :=
  pairZeroSyncFayCore_I₀Prop_of_tateDelta
    (Eventually.of_forall fun m hb => pzBNew_holoAlt₁ m hb)
    (Eventually.of_forall fun m hb => pzBNew_innerEq₁ m hb)
    (Eventually.of_forall fun m hb => pzBNew_generates₁ m hb)
    (Eventually.of_forall fun _ => tateDelta_eq_true _)

end ArithCoh.Jorgenson.Degeneration.PairZero
