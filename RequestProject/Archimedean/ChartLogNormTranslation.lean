module

public import RequestProject.Archimedean.ChartLogNormWeakDerivative
public import Mathlib.MeasureTheory.Group.Integral

/-!
# Translating the actual logarithmic singularity

Translation preserves the original Lebesgue measure and the literal real
Wirtinger operator. The resulting locally integrable logarithm has the
proved weak complementary derivative at any complex chart point. Smoothness
is asserted only away from the actual pole. These are prerequisites for a
cutoff parametrix; no residual or global Green kernel is supplied here.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Set
open scoped Topology ContDiff

namespace ArithCoh.Archimedean

/-- The literal logarithmic coefficient centered at an actual chart point. -/
def chartLogNormAt (a z : ℂ) : ℂ := chartLogNorm (z - a)

@[simp] theorem chartLogNormAt_pole (a : ℂ) : chartLogNormAt a a = 0 := by
  simp [chartLogNormAt]

/-- Actual smoothness off the pole, not a regular-part premise. -/
theorem chartLogNorm_contDiffAt {z : ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ chartLogNorm z := by
  have hn : ContDiffAt ℝ ∞ (fun w : ℂ => ‖w‖) z := contDiffAt_norm ℂ hz
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp z
    (hn.log (norm_ne_zero_iff.mpr hz))

theorem chartLogNormAt_contDiffAt (a : ℂ) {z : ℂ} (hz : z ≠ a) :
    ContDiffAt ℝ ∞ (chartLogNormAt a) z := by
  have hshift : ContDiffAt ℝ ∞ (fun w : ℂ => w - a) z :=
    (contDiffAt_id : ContDiffAt ℝ ∞ (id : ℂ → ℂ) z).sub
      (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : ℂ => a) z)
  exact (chartLogNorm_contDiffAt (sub_ne_zero.mpr hz)).comp z hshift

/-- Translation of the original genuine local area integrability. -/
theorem chartLogNormAt_locallyIntegrable (a : ℂ) :
    LocallyIntegrable (chartLogNormAt a) volume := by
  have hm : LocallyIntegrable chartLogNorm
      (Measure.map (Homeomorph.addRight (-a)) volume) := by
    simpa only [Homeomorph.coe_addRight, map_add_right_eq_self] using
      chartLogNorm_locallyIntegrable
  have ht := (locallyIntegrable_map_homeomorph (Homeomorph.addRight (-a))
    (μ := (volume : Measure ℂ))).mp hm
  simpa only [chartLogNormAt, Function.comp_def, Homeomorph.coe_addRight,
    sub_eq_add_neg] using ht

/-- The translated reciprocal is also genuinely locally integrable. -/
theorem chartReciprocalAt_locallyIntegrable (a : ℂ) :
    LocallyIntegrable (fun z : ℂ => (z - a)⁻¹) volume := by
  have hm : LocallyIntegrable (fun z : ℂ => z⁻¹)
      (Measure.map (Homeomorph.addRight (-a)) volume) := by
    simpa only [Homeomorph.coe_addRight, map_add_right_eq_self] using
      complexInv_locallyIntegrable
  have ht := (locallyIntegrable_map_homeomorph (Homeomorph.addRight (-a))
    (μ := (volume : Measure ℂ))).mp hm
  simpa only [Function.comp_def, Homeomorph.coe_addRight, sub_eq_add_neg] using ht

/-- Literal derivative translation, including the totalized fderiv convention. -/
theorem chartLogNorm_testDpartial_add_right (φ : ℂ → ℂ) (a z : ℂ) :
    localDpartial (fun w => φ (w + a)) z = localDpartial φ (z + a) := by
  simp only [localDpartial, fderiv_comp_add_right]

/-- The translated first-order singular pairing is an actual Lebesgue integral. -/
theorem chartReciprocalAt_mul_integrable (a : ℂ) {φ : ℂ → ℂ}
    (hc : HasCompactSupport φ) (hφ : Continuous φ) :
    Integrable (fun z : ℂ => (z - a)⁻¹ * φ z) volume :=
  (chartReciprocalAt_locallyIntegrable a).integrable_smul_right_of_hasCompactSupport hφ hc

/-- The origin calculation transports to every original chart point with the
same one-half factor and ordinary Lebesgue area. -/
theorem chartLogNormAt_mul_localDpartial_integral (a : ℂ) {φ : ℂ → ℂ}
    (hc : HasCompactSupport φ) (hφ : ContDiff ℝ 1 φ) :
    (∫ z : ℂ, chartLogNormAt a z * localDpartial φ z) =
      -(2 : ℂ)⁻¹ * (∫ z : ℂ, (z - a)⁻¹ * φ z) := by
  have ht : HasCompactSupport (fun z : ℂ => φ (z + a)) :=
    hc.comp_homeomorph (Homeomorph.addRight a)
  have hshift : ContDiff ℝ 1 (fun z : ℂ => z + a) :=
    (contDiff_id : ContDiff ℝ 1 (id : ℂ → ℂ)).add
      (contDiff_const : ContDiff ℝ 1 (fun _ : ℂ => a))
  have hdt : ContDiff ℝ 1 (fun z : ℂ => φ (z + a)) := hφ.comp hshift
  have hleft : (∫ z : ℂ, chartLogNormAt a z * localDpartial φ z) =
      (∫ z : ℂ, chartLogNorm z * localDpartial (fun w => φ (w + a)) z) := by
    simpa only [chartLogNormAt, add_sub_cancel_right,
      chartLogNorm_testDpartial_add_right] using
      (integral_add_right_eq_self
        (fun z : ℂ => chartLogNormAt a z * localDpartial φ z) a).symm
  have hright : (∫ z : ℂ, z⁻¹ * φ (z + a)) =
      (∫ z : ℂ, (z - a)⁻¹ * φ z) := by
    simpa only [add_sub_cancel_right] using
      (integral_add_right_eq_self (fun z : ℂ => (z - a)⁻¹ * φ z) a)
  rw [hleft, chartLogNorm_mul_localDpartial_integral ht hdt, hright]

end ArithCoh.Archimedean
