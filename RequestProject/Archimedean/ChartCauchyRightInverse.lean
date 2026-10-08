module

public import RequestProject.Archimedean.ChartCauchyFundamentalIdentity

/-! # The normalized Cauchy transform is an actual right inverse of `localDbar` -/

@[expose] public noncomputable section

open Complex MeasureTheory
open scoped ContDiff

namespace ArithCoh.Archimedean

/-- Translating and reflecting the input changes the Wirtinger sign. -/
theorem localDbar_comp_sub_left {f : ℂ → ℂ} (hf : Differentiable ℝ f) (z w : ℂ) :
    localDbar (fun ζ => f (z - ζ)) w = -localDbar f (z - w) := by
  simpa only [Function.comp_def, star_neg, star_one, mul_neg_one] using
    localDbar_comp_of_hasDerivAt (hf (z - w)) ((hasDerivAt_id w).const_sub z)

/-- The genuine normalized kernel solves the literal local Wirtinger equation. -/
theorem cauchyTransform_localDbar_rightInverse {f : ℂ → ℂ}
    (hc : HasCompactSupport f) (hf : ContDiff ℝ 1 f) (z : ℂ) :
    localDbar (cauchyTransform f) z = f z := by
  have hcg : HasCompactSupport (fun w => f (z - w)) :=
    hc.comp_homeomorph (Homeomorph.subLeft z)
  have hfg : ContDiff ℝ 1 (fun w => f (z - w)) :=
    hf.comp (contDiff_const.sub contDiff_id)
  have hi := complexInv_mul_localDbar_integral hcg hfg
  simp only [localDbar_comp_sub_left (hf.differentiable one_ne_zero),
    mul_neg, integral_neg, sub_zero] at hi
  have hi' : (∫ w : ℂ, w⁻¹ * localDbar f (z - w)) = (Real.pi : ℂ) * f z := by
    simpa using congrArg Neg.neg hi
  rw [cauchyTransform_localDbar hc hf]
  calc
    (∫ w : ℂ, cauchyKernel w * localDbar f (z - w)) =
        ∫ w : ℂ, (Real.pi : ℂ)⁻¹ * (w⁻¹ * localDbar f (z - w)) := by
      apply integral_congr_ae
      filter_upwards with w
      simp only [cauchyKernel, one_div, mul_inv_rev]
      ring
    _ = (Real.pi : ℂ)⁻¹ * (∫ w : ℂ, w⁻¹ * localDbar f (z - w)) :=
      integral_const_mul _ _
    _ = f z := by
      rw [hi', ← mul_assoc, inv_mul_cancel₀ (ofReal_ne_zero.mpr Real.pi_ne_zero), one_mul]

/-- The right-inverse identity as an equality of functions. -/
theorem localDbar_cauchyTransform {f : ℂ → ℂ}
    (hc : HasCompactSupport f) (hf : ContDiff ℝ 1 f) :
    localDbar (cauchyTransform f) = f :=
  funext (cauchyTransform_localDbar_rightInverse hc hf)

end ArithCoh.Archimedean
