module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Literal weighted-to-unweighted scalar L2 multiplication

A measurable coefficient whose squared norm is bounded by a constant times
the density gives a bounded map from the weighted L2 space to the original
measure's L2 space. The vanishing-density locus is handled explicitly, so the
map and its representative formula are well defined on actual a.e. classes.
-/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped InnerProductSpace NNReal ENNReal

namespace ArithCoh.Archimedean

variable {X : Type*} [MeasurableSpace X]

theorem scalarL2_norm_sq_integral (μ : Measure X) (f : Lp ℂ 2 μ) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def,
    ← integral_re (L2.integrable_inner f f)]
  apply integral_congr_ae
  exact Eventually.of_forall (fun x => (norm_sq_eq_re_inner (𝕜 := ℂ) (f x)).symm)

theorem scalarL2_toLp_norm_sq_integral (μ : Measure X) {f : X → ℂ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [scalarL2_norm_sq_integral]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx]

variable (μ : Measure X) (w : X → ℝ≥0) (hw : Measurable w)
  (a : X → ℂ) (ha : Measurable a) (B : ℝ) (hB : 0 ≤ B)
  (hbound : ∀ x, ‖a x‖ ^ 2 ≤ B * (w x : ℝ))

include hbound in
theorem weightedL2Coefficient_eq_zero {x : X} (hx : w x = 0) : a x = 0 := by
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  exact le_antisymm (by simpa only [hx, NNReal.coe_zero, mul_zero] using hbound x)
    (sq_nonneg _)

include hw hbound in
/-- Equality for the weighted measure becomes equality of the literal
products for the unweighted measure, including the zero-density locus. -/
theorem weightedL2Mul_congr_ae {f g : X → ℂ}
    (hfg : f =ᵐ[μ.withDensity (fun x => (w x : ℝ≥0∞))] g) :
    (fun x => a x * f x) =ᵐ[μ] fun x => a x * g x := by
  filter_upwards [(ae_withDensity_iff hw.coe_nnreal_ennreal).mp hfg] with x hx
  by_cases hxw : w x = 0
  · rw [weightedL2Coefficient_eq_zero w a B hbound hxw, zero_mul, zero_mul]
  · have he : (w x : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hxw
    exact congrArg (fun t : ℂ => a x * t) (hx he)

include hw ha hbound in
theorem weightedL2Mul_aestronglyMeasurable {f : X → ℂ}
    (hf : MemLp f 2 (μ.withDensity (fun x => (w x : ℝ≥0∞)))) :
    AEStronglyMeasurable (fun x => a x * f x) μ := by
  have hwm : AEStronglyMeasurable (fun x => (w x : ℝ) • f x) μ :=
    (aestronglyMeasurable_withDensity_iff hw).mp hf.aestronglyMeasurable
  have hq : Measurable (fun x => a x / ((w x : ℝ) : ℂ)) :=
    ha.div (Complex.continuous_ofReal.measurable.comp hw.coe_nnreal_real)
  have hm := hq.aestronglyMeasurable.mul hwm
  convert hm using 1
  funext x
  change a x * f x = (a x / ((w x : ℝ) : ℂ)) * ((w x : ℝ) • f x)
  by_cases hxw : w x = 0
  · simp only [weightedL2Coefficient_eq_zero w a B hbound hxw,
      zero_mul, zero_div]
  · have hc : ((w x : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (NNReal.coe_ne_zero.mpr hxw)
    change a x * f x = (a x / ((w x : ℝ) : ℂ)) * (((w x : ℝ) : ℂ) * f x)
    rw [← mul_assoc, div_mul_cancel₀ _ hc]

include hw in
theorem weightedL2_weightedNorm_integrable {f : X → ℂ}
    (hf : MemLp f 2 (μ.withDensity (fun x => (w x : ℝ≥0∞)))) :
    Integrable (fun x => (w x : ℝ) * ‖f x‖ ^ 2) μ := by
  have hi := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  simpa only [smul_eq_mul] using (integrable_withDensity_iff_integrable_coe_smul hw).mp hi

include hw ha hbound in
theorem weightedL2Mul_memLp {f : X → ℂ}
    (hf : MemLp f 2 (μ.withDensity (fun x => (w x : ℝ≥0∞)))) :
    MemLp (fun x => a x * f x) 2 μ := by
  have hm := weightedL2Mul_aestronglyMeasurable μ w hw a ha B hbound hf
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  apply ((weightedL2_weightedNorm_integrable μ w hw hf).const_mul B).mono'
    (hm.norm.pow 2)
  filter_upwards [] with x
  change ‖‖a x * f x‖ ^ 2‖ ≤ B * ((w x : ℝ) * ‖f x‖ ^ 2)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
  calc
    ‖a x‖ ^ 2 * ‖f x‖ ^ 2 ≤ (B * (w x : ℝ)) * ‖f x‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (hbound x) (sq_nonneg _)
    _ = B * ((w x : ℝ) * ‖f x‖ ^ 2) := mul_assoc _ _ _

def weightedL2Mul (f : Lp ℂ 2 (μ.withDensity (fun x => (w x : ℝ≥0∞)))) : Lp ℂ 2 μ :=
  (weightedL2Mul_memLp μ w hw a ha B hbound (Lp.memLp f)).toLp (fun x => a x * f x)

theorem weightedL2Mul_ae (f : Lp ℂ 2 (μ.withDensity (fun x => (w x : ℝ≥0∞)))) :
    weightedL2Mul μ w hw a ha B hbound f =ᵐ[μ] fun x => a x * f x :=
  (weightedL2Mul_memLp μ w hw a ha B hbound (Lp.memLp f)).coeFn_toLp

def weightedL2MulLinear :
    Lp ℂ 2 (μ.withDensity (fun x => (w x : ℝ≥0∞))) →ₗ[ℂ] Lp ℂ 2 μ where
  toFun := weightedL2Mul μ w hw a ha B hbound
  map_add' f g := by
    apply Lp.ext
    filter_upwards [weightedL2Mul_ae μ w hw a ha B hbound (f + g),
      weightedL2Mul_ae μ w hw a ha B hbound f,
      weightedL2Mul_ae μ w hw a ha B hbound g,
      Lp.coeFn_add (weightedL2Mul μ w hw a ha B hbound f)
        (weightedL2Mul μ w hw a ha B hbound g),
      weightedL2Mul_congr_ae μ w hw a B hbound (Lp.coeFn_add f g)]
      with x hsum hf hg hout hin
    simp only [Pi.add_apply] at hsum hf hg hout hin
    rw [hsum, hout, hf, hg]
    exact hin.trans (mul_add _ _ _)
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [weightedL2Mul_ae μ w hw a ha B hbound (c • f),
      weightedL2Mul_ae μ w hw a ha B hbound f,
      Lp.coeFn_smul c (weightedL2Mul μ w hw a ha B hbound f),
      weightedL2Mul_congr_ae μ w hw a B hbound (Lp.coeFn_smul c f)]
      with x hsmul hf hout hin
    simp only [Pi.smul_apply, smul_eq_mul] at hsmul hf hout hin
    change weightedL2Mul μ w hw a ha B hbound (c • f) x =
      (c • weightedL2Mul μ w hw a ha B hbound f) x
    rw [hsmul, hout, hf]
    simpa only [smul_eq_mul] using hin.trans (mul_left_comm _ _ _)

theorem weightedL2Mul_norm_sq_le
    (f : Lp ℂ 2 (μ.withDensity (fun x => (w x : ℝ≥0∞)))) :
    ‖weightedL2Mul μ w hw a ha B hbound f‖ ^ 2 ≤ B * ‖f‖ ^ 2 := by
  have hi := weightedL2_weightedNorm_integrable μ w hw (Lp.memLp f)
  have ho := weightedL2Mul_memLp μ w hw a ha B hbound (Lp.memLp f)
  rw [weightedL2Mul, scalarL2_toLp_norm_sq_integral,
    scalarL2_norm_sq_integral, integral_withDensity_eq_integral_smul hw]
  change (∫ x, ‖a x * f x‖ ^ 2 ∂μ) ≤ B * ∫ x, (w x : ℝ) * ‖f x‖ ^ 2 ∂μ
  rw [← integral_const_mul]
  apply integral_mono
    ((memLp_two_iff_integrable_sq_norm ho.aestronglyMeasurable).mp ho)
    (hi.const_mul B)
  intro x
  change ‖a x * f x‖ ^ 2 ≤ B * ((w x : ℝ) * ‖f x‖ ^ 2)
  rw [norm_mul, mul_pow]
  exact (mul_le_mul_of_nonneg_right (hbound x) (sq_nonneg _)).trans_eq (mul_assoc _ _ _)

include hB in
theorem weightedL2Mul_norm_le
    (f : Lp ℂ 2 (μ.withDensity (fun x => (w x : ℝ≥0∞)))) :
    ‖weightedL2Mul μ w hw a ha B hbound f‖ ≤ Real.sqrt B * ‖f‖ := by
  have hsq := weightedL2Mul_norm_sq_le μ w hw a ha B hbound f
  have hnonneg := mul_nonneg (Real.sqrt_nonneg B) (norm_nonneg f)
  have he : (Real.sqrt B * ‖f‖) ^ 2 = B * ‖f‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hB]
  nlinarith [norm_nonneg (weightedL2Mul μ w hw a ha B hbound f)]

/-- The actual bounded weighted-to-unweighted multiplication operator. -/
def weightedL2MulCLM :
    Lp ℂ 2 (μ.withDensity (fun x => (w x : ℝ≥0∞))) →L[ℂ] Lp ℂ 2 μ :=
  (weightedL2MulLinear μ w hw a ha B hbound).mkContinuous (Real.sqrt B)
    (weightedL2Mul_norm_le μ w hw a ha B hB hbound)

theorem weightedL2MulCLM_ae
    (f : Lp ℂ 2 (μ.withDensity (fun x => (w x : ℝ≥0∞)))) :
    weightedL2MulCLM μ w hw a ha B hB hbound f =ᵐ[μ] fun x => a x * f x :=
  weightedL2Mul_ae μ w hw a ha B hbound f

end ArithCoh.Archimedean
