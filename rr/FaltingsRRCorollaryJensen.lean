import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # R06: Jensen's inequality for the log-norm (M17)

Faltings, *Calculus on arithmetic surfaces*, p. 407 (proof of the Corollary): "We need a section
`0 ≠ f ∈ Γ(X, L^n)` such that for `v ∈ S_∞`, `∫ log ‖f‖_v dμ_v ≤ 0`. By Jensen's inequality
(`log` concave, `log ∫ f ≥ ∫ log f`) it is sufficient if `∫ ‖f‖²_v dμ_v ≤ 1`."

`(X, μ)` is a probability space (`μ_Ar` has total mass one); `f : X → ℂ` is a section in a
measurable unitary frame. Lean's `Real.log 0 = 0`, so the zero set of `f` must be null
(`∀ᵐ x, f x ≠ 0`); for a nonzero holomorphic section on `X_v` it is finite.

Proved here:
* `faltingsRRCor_jensen`: `∫ log ‖f‖ dμ ≤ ½ log ∫ ‖f‖² dμ` (Jensen for the concave `log`);
* `faltingsRRCor_logNorm_nonpos`: `∫ ‖f‖² dμ ≤ 1 → ∫ log ‖f‖ dμ ≤ 0` (if `log ‖f‖` is not
  integrable the Bochner integral is `0` and the bound holds trivially; mathematically the integral
  is then `−∞`, since `log⁺ ‖f‖ ≤ ‖f‖²` is integrable).
-/
noncomputable section
set_option autoImplicit false
open MeasureTheory

namespace ArithCoh.Faltings.RRCorollary

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

/-- **R06, Jensen** (p. 407): `∫ log ‖f‖ dμ ≤ ½ · log ∫ ‖f‖² dμ` on a probability space. -/
theorem faltingsRRCor_jensen (f : X → ℂ) (hf : MemLp f 2 μ) (hae : ∀ᵐ x ∂μ, f x ≠ 0)
    (hlog : Integrable (fun x => Real.log ‖f x‖) μ) :
    (∫ x, Real.log ‖f x‖ ∂μ) ≤ (1 / 2) * Real.log (∫ x, ‖f x‖ ^ 2 ∂μ) := by
  have hint : Integrable (fun x => ‖f x‖ ^ 2) μ := hf.integrable_norm_pow two_ne_zero
  set a := ∫ x, ‖f x‖ ^ 2 ∂μ with ha_def
  have ha : 0 < a := by
    have h0 : 0 ≤ᵐ[μ] fun x => ‖f x‖ ^ 2 := Filter.Eventually.of_forall fun x => sq_nonneg _
    rw [ha_def, integral_pos_iff_support_of_nonneg_ae h0 hint]
    have hsupp : Function.support (fun x => ‖f x‖ ^ 2) = {x | f x ≠ 0} := by
      ext x; simp
    rw [hsupp, pos_iff_ne_zero]
    intro h
    have h2 : ∀ᵐ x ∂μ, x ∉ {x | f x ≠ 0} := measure_eq_zero_iff_ae_notMem.mp h
    have h3 : ∀ᵐ x ∂μ, False := by
      filter_upwards [h2, hae] with x hx1 hx2
      exact hx1 hx2
    have : μ Set.univ = 0 := by
      rw [← Set.compl_empty, ← ae_iff.mp h3]; simp
    simp at this
  -- pointwise: `2 log ‖f‖ - log a ≤ ‖f‖² / a - 1`
  have hpt : ∀ᵐ x ∂μ, 2 * Real.log ‖f x‖ - Real.log a ≤ ‖f x‖ ^ 2 / a - 1 := by
    filter_upwards [hae] with x hx
    have hx0 : 0 < ‖f x‖ := norm_pos_iff.mpr hx
    have h := Real.log_le_sub_one_of_pos (div_pos (pow_pos hx0 2) ha)
    rw [Real.log_div (pow_pos hx0 2).ne' ha.ne', Real.log_pow] at h
    push_cast at h
    linarith
  have hL : Integrable (fun x => 2 * Real.log ‖f x‖ - Real.log a) μ :=
    (hlog.const_mul 2).sub (integrable_const _)
  have hR : Integrable (fun x => ‖f x‖ ^ 2 / a - 1) μ := (hint.div_const a).sub (integrable_const _)
  have hmono := integral_mono_ae hL hR hpt
  rw [integral_sub (hlog.const_mul 2) (integrable_const _), integral_sub (hint.div_const a)
    (integrable_const _), integral_const_mul, integral_div, integral_const, integral_const] at hmono
  simp only [probReal_univ, smul_eq_mul, one_mul] at hmono
  rw [← ha_def, div_self ha.ne'] at hmono
  linarith

/-- **R06, the form used on p. 407**: `∫ ‖f‖² dμ ≤ 1` implies `∫ log ‖f‖ dμ ≤ 0`. -/
theorem faltingsRRCor_logNorm_nonpos (f : X → ℂ) (hf : MemLp f 2 μ) (hae : ∀ᵐ x ∂μ, f x ≠ 0)
    (h1 : (∫ x, ‖f x‖ ^ 2 ∂μ) ≤ 1) : (∫ x, Real.log ‖f x‖ ∂μ) ≤ 0 := by
  by_cases hlog : Integrable (fun x => Real.log ‖f x‖) μ
  · have hJ := faltingsRRCor_jensen μ f hf hae hlog
    have hnn : 0 ≤ ∫ x, ‖f x‖ ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
    have : Real.log (∫ x, ‖f x‖ ^ 2 ∂μ) ≤ 0 := Real.log_nonpos hnn h1
    linarith
  · rw [integral_undef hlog]

end ArithCoh.Faltings.RRCorollary
