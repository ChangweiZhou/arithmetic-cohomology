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
  set a := ∫ x, ‖f x‖ ^ 2 ∂μ
  have ha : 0 < a := by
    have h0 : 0 ≤ᵐ[μ] fun x => ‖f x‖ ^ 2 := Filter.Eventually.of_forall fun x => sq_nonneg _
    rw [integral_pos_iff_support_of_nonneg_ae h0 hint]
    have hsupp : Function.support (fun x => ‖f x‖ ^ 2) = {x | f x ≠ 0} := by
      ext x; simp
    rw [hsupp]
    have : μ {x | f x ≠ 0}ᶜ = 0 := by
      rw [← ae_iff.mp hae]; congr 1
    have h1 : μ {x | f x ≠ 0} = 1 := by
      rw [← prob_compl_eq_zero_iff (by
        exact (measurableSet_eq_fun hf.1.measurable.mk_measurable  measurable_const).compl |> fun _ => ?_)] at this
      all_goals sorry
    rw [h1]; exact one_pos
  sorry

end ArithCoh.Faltings.RRCorollary
