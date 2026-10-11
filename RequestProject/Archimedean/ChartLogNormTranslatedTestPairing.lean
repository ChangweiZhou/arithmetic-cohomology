module

public import RequestProject.Archimedean.ChartCutoffLogResidual
public import RequestProject.Archimedean.ChartLogTestProductCalculus

/-!
# Literal translated logarithmic pairings on actual smooth tests

The pairing is an integral-defined linear map. Its coordinate weak identities
and Laplacian point charge are transported from the already proved origin
calculation by the actual translation-invariant Lebesgue measure.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Set TopologicalSpace
open scoped Topology ContDiff Distributions

namespace ArithCoh.Archimedean

theorem chartLogNormAt_test_integrable (a : ℂ) {Ω : Opens ℂ} (φ : 𝓓(Ω, ℂ)) :
    Integrable (fun z => chartLogNormAt a z * φ z) volume :=
  (chartLogNormAt_locallyIntegrable a).integrable_smul_right_of_hasCompactSupport
    φ.contDiff.continuous φ.hasCompactSupport

/-- The genuine integral pairing, linear on the actual compact test space. -/
def chartLogNormAtTestPairing (a : ℂ) (Ω : Opens ℂ) : 𝓓(Ω, ℂ) →ₗ[ℂ] ℂ where
  toFun φ := ∫ z, chartLogNormAt a z * φ z
  map_add' φ ψ := by
    change (∫ z, chartLogNormAt a z * (φ z + ψ z)) = _
    simp only [mul_add]
    exact integral_add (chartLogNormAt_test_integrable a φ)
      (chartLogNormAt_test_integrable a ψ)
  map_smul' c φ := by
    change (∫ z, chartLogNormAt a z * (c * φ z)) = c * (∫ z, chartLogNormAt a z * φ z)
    simp_rw [mul_left_comm (chartLogNormAt a _) c]
    exact integral_const_mul c _

@[simp] theorem chartLogNormAtTestPairing_apply (a : ℂ) {Ω : Opens ℂ} (φ : 𝓓(Ω, ℂ)) :
    chartLogNormAtTestPairing a Ω φ = ∫ z, chartLogNormAt a z * φ z := rfl

theorem chartReciprocalAt_re_test_integrable (a : ℂ) {Ω : Opens ℂ} (φ : 𝓓(Ω, ℂ)) :
    Integrable (fun z : ℂ => (((z - a)⁻¹).re : ℂ) * φ z) volume := by
  have h := complexInv_re_mul_integrable
    (φ.hasCompactSupport.comp_homeomorph (Homeomorph.addRight a))
    (φ.contDiff.continuous.comp (continuous_id.add continuous_const))
  have hh := h.comp_sub_right a
  change Integrable (fun z : ℂ => (((z - a)⁻¹).re : ℂ) * φ ((z - a) + a)) volume at hh
  simpa only [sub_add_cancel] using hh

theorem chartReciprocalAt_neg_im_test_integrable (a : ℂ) {Ω : Opens ℂ} (φ : 𝓓(Ω, ℂ)) :
    Integrable (fun z : ℂ => (-(((z - a)⁻¹).im : ℂ)) * φ z) volume := by
  have h := complexInv_neg_im_mul_integrable
    (φ.hasCompactSupport.comp_homeomorph (Homeomorph.addRight a))
    (φ.contDiff.continuous.comp (continuous_id.add continuous_const))
  have hh := h.comp_sub_right a
  change Integrable (fun z : ℂ => (-(((z - a)⁻¹).im : ℂ)) * φ ((z - a) + a)) volume at hh
  simpa only [sub_add_cancel] using hh

/-- The genuine horizontal weak derivative at an arbitrary pole. -/
theorem chartLogNormAtTestPairing_directional_one (a : ℂ) {Ω : Opens ℂ} (φ : 𝓓(Ω, ℂ)) :
    chartLogNormAtTestPairing a Ω (chartDirectional Ω 1 φ) =
      -(∫ z : ℂ, (((z - a)⁻¹).re : ℂ) * φ z) := by
  have hc : HasCompactSupport (fun z : ℂ => φ (z + a)) :=
    φ.hasCompactSupport.comp_homeomorph (Homeomorph.addRight a)
  have hs : ContDiff ℝ 1 (fun z : ℂ => z + a) :=
    (contDiff_id : ContDiff ℝ 1 (id : ℂ → ℂ)).add
      (contDiff_const : ContDiff ℝ 1 (fun _ : ℂ => a))
  have hd : ContDiff ℝ 1 (fun z : ℂ => φ (z + a)) :=
    (φ.contDiff.of_le (by simp)).comp hs
  have hl : chartLogNormAtTestPairing a Ω (chartDirectional Ω 1 φ) =
      ∫ z : ℂ, chartLogNorm z * fderiv ℝ (fun w => φ (w + a)) z 1 := by
    change (∫ z, chartLogNormAt a z * fderiv ℝ φ z 1) = _
    simpa only [chartLogNormAt, add_sub_cancel_right, fderiv_comp_add_right] using
      (integral_add_right_eq_self
        (fun z : ℂ => chartLogNormAt a z * fderiv ℝ φ z 1) a).symm
  have hr : (∫ z : ℂ, ((z⁻¹).re : ℂ) * φ (z + a)) =
      (∫ z : ℂ, (((z - a)⁻¹).re : ℂ) * φ z) := by
    simpa only [add_sub_cancel_right] using
      integral_add_right_eq_self (fun z : ℂ => (((z - a)⁻¹).re : ℂ) * φ z) a
  rw [hl, chartLogNorm_mul_fderiv_one_integral hc hd, hr]

/-- The genuine vertical weak derivative, preserving its imaginary-part sign. -/
theorem chartLogNormAtTestPairing_directional_I (a : ℂ) {Ω : Opens ℂ} (φ : 𝓓(Ω, ℂ)) :
    chartLogNormAtTestPairing a Ω (chartDirectional Ω I φ) =
      -(∫ z : ℂ, (-(((z - a)⁻¹).im : ℂ)) * φ z) := by
  have hc : HasCompactSupport (fun z : ℂ => φ (z + a)) :=
    φ.hasCompactSupport.comp_homeomorph (Homeomorph.addRight a)
  have hs : ContDiff ℝ 1 (fun z : ℂ => z + a) :=
    (contDiff_id : ContDiff ℝ 1 (id : ℂ → ℂ)).add
      (contDiff_const : ContDiff ℝ 1 (fun _ : ℂ => a))
  have hd : ContDiff ℝ 1 (fun z : ℂ => φ (z + a)) :=
    (φ.contDiff.of_le (by simp)).comp hs
  have hl : chartLogNormAtTestPairing a Ω (chartDirectional Ω I φ) =
      ∫ z : ℂ, chartLogNorm z * fderiv ℝ (fun w => φ (w + a)) z I := by
    change (∫ z, chartLogNormAt a z * fderiv ℝ φ z I) = _
    simpa only [chartLogNormAt, add_sub_cancel_right, fderiv_comp_add_right] using
      (integral_add_right_eq_self
        (fun z : ℂ => chartLogNormAt a z * fderiv ℝ φ z I) a).symm
  have hr : (∫ z : ℂ, (-((z⁻¹).im : ℂ)) * φ (z + a)) =
      (∫ z : ℂ, (-(((z - a)⁻¹).im : ℂ)) * φ z) := by
    simpa only [add_sub_cancel_right] using
      integral_add_right_eq_self (fun z : ℂ => (-(((z - a)⁻¹).im : ℂ)) * φ z) a
  rw [hl, chartLogNorm_mul_fderiv_I_integral hc hd, hr]

/-- Translation as a genuine whole-plane compact test, with the same coefficient function. -/
def chartLogTranslateTest (a : ℂ) {Ω : Opens ℂ} (φ : 𝓓(Ω, ℂ)) : 𝓓((⊤ : Opens ℂ), ℂ) where
  toFun z := φ (z + a)
  contDiff' := φ.contDiff.comp
    ((contDiff_id : ContDiff ℝ ∞ (id : ℂ → ℂ)).add
      (contDiff_const : ContDiff ℝ ∞ (fun _ : ℂ => a)))
  hasCompactSupport' := φ.hasCompactSupport.comp_homeomorph (Homeomorph.addRight a)
  tsupport_subset' := subset_univ _

/-- The literal Hessian trace commutes with translation; no smoothness is silently inferred. -/
theorem chartLog_laplacian_comp_add_right (f : ℂ → ℂ) (a z : ℂ) :
    localEuclideanLaplacian (fun w => f (w + a)) z = localEuclideanLaplacian f (z + a) := by
  have hf : fderiv ℝ (fun w => f (w + a)) = fun w => fderiv ℝ f (w + a) :=
    funext fun w => fderiv_comp_add_right a
  simp only [localEuclideanLaplacian, hf, fderiv_comp_add_right]

/-- The actual translated point charge on the original chart test Laplacian. -/
theorem chartLogNormAtTestPairing_laplacian (a : ℂ) {Ω : Opens ℂ} (φ : 𝓓(Ω, ℂ)) :
    chartLogNormAtTestPairing a Ω (chartLaplacian Ω φ) =
      (2 * (Real.pi : ℂ)) * φ a := by
  have hl : chartLogNormAtTestPairing a Ω (chartLaplacian Ω φ) =
      ∫ z : ℂ, chartLogNorm z * localEuclideanLaplacian (chartLogTranslateTest a φ) z := by
    change (∫ z, chartLogNormAt a z * chartLaplacian Ω φ z) =
      ∫ z, chartLogNorm z * localEuclideanLaplacian (fun w => φ (w + a)) z
    simp only [chartLog_chartLaplacian_eq_localEuclideanLaplacian,
      chartLog_laplacian_comp_add_right]
    simpa only [chartLogNormAt, add_sub_cancel_right] using
      (integral_add_right_eq_self
        (fun z : ℂ => chartLogNormAt a z * localEuclideanLaplacian φ z) a).symm
  rw [hl, chartLogNorm_laplacian_test_integral]
  change (2 * (Real.pi : ℂ)) * φ (0 + a) = _
  rw [zero_add]

end ArithCoh.Archimedean
