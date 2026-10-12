module

public import RequestProject.Archimedean.ChartLogNormDerivative
public import RequestProject.Archimedean.ChartCauchyArea
public import RequestProject.Archimedean.ChartCauchyFundamentalIdentity
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The genuine weak derivative of the logarithmic norm

One-dimensional integration by parts is applied on horizontal and vertical
lines avoiding the origin. Fubini's theorem discards the single exceptional
transverse coordinate; all products are proved integrable first. Consequently
there is no unproved boundary flux or differentiability claim at the pole.
The final weak Wirtinger identity has the literal coefficient one half.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Set Filter
open scoped Topology ContDiff Distributions

namespace ArithCoh.Archimedean

/-- Differentiation of the actual compact test along a horizontal line. -/
theorem chartC1_hasDerivAt_horizontal {φ : ℂ → ℂ} (hφ : ContDiff ℝ 1 φ)
    (x y : ℝ) :
    HasDerivAt (fun t : ℝ => φ ((t : ℂ) + y * I))
      (fderiv ℝ φ ((x : ℂ) + y * I) 1) x := by
  have hline : HasDerivAt (fun t : ℝ => (t : ℂ) + y * I) 1 x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((y : ℂ) * I)
  exact (hφ.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt x hline

/-- Differentiation of the actual compact test along a vertical line. -/
theorem chartC1_hasDerivAt_vertical {φ : ℂ → ℂ} (hφ : ContDiff ℝ 1 φ)
    (x y : ℝ) :
    HasDerivAt (fun t : ℝ => φ ((x : ℂ) + t * I))
      (fderiv ℝ φ ((x : ℂ) + y * I) I) y := by
  have hline : HasDerivAt (fun t : ℝ => (x : ℂ) + t * I) I y := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const I).const_add (x : ℂ)
  exact (hφ.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt y hline

/-- The logarithm can be paired with every actual first test derivative. -/
theorem chartLogNorm_mul_fderiv_integrable {φ : ℂ → ℂ}
    (hc : HasCompactSupport φ) (hφ : ContDiff ℝ 1 φ) (v : ℂ) :
    Integrable (fun z => chartLogNorm z * fderiv ℝ φ z v) volume :=
  chartLogNorm_mul_integrable (hc.fderiv_apply (𝕜 := ℝ) v)
    ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const)

/-- Horizontal weak differentiation, with the exceptional horizontal line
removed by Fubini and its transverse singleton having measure zero. -/
theorem chartLogNorm_mul_fderiv_one_integral {φ : ℂ → ℂ}
    (hc : HasCompactSupport φ) (hφ : ContDiff ℝ 1 φ) :
    (∫ z : ℂ, chartLogNorm z * fderiv ℝ φ z 1) =
      -(∫ z : ℂ, ((z⁻¹).re : ℂ) * φ z) := by
  have hd := integrable_complexToProduct (chartLogNorm_mul_fderiv_integrable hc hφ 1)
  have hk := integrable_complexToProduct (complexInv_re_mul_integrable hc hφ.continuous)
  have hl := integrable_complexToProduct (chartLogNorm_mul_integrable hc hφ.continuous)
  rw [← integral_complexToProduct (fun z => chartLogNorm z * fderiv ℝ φ z 1),
    ← integral_complexToProduct (fun z : ℂ => ((z⁻¹).re : ℂ) * φ z),
    integral_prod_symm _ hd, integral_prod_symm _ hk, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [hd.prod_left_ae, hk.prod_left_ae, hl.prod_left_ae,
    (volume : Measure ℝ).ae_ne 0] with y hdy hky hly hy
  exact integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x => chartLogNorm_hasDerivAt_horizontal x y hy)
    (fun x => chartC1_hasDerivAt_horizontal hφ x y) hdy hky hly

/-- Vertical weak differentiation by the same genuine one-dimensional calculation. -/
theorem chartLogNorm_mul_fderiv_I_integral {φ : ℂ → ℂ}
    (hc : HasCompactSupport φ) (hφ : ContDiff ℝ 1 φ) :
    (∫ z : ℂ, chartLogNorm z * fderiv ℝ φ z I) =
      -(∫ z : ℂ, (-((z⁻¹).im : ℂ)) * φ z) := by
  have hd := integrable_complexToProduct (chartLogNorm_mul_fderiv_integrable hc hφ I)
  have hk := integrable_complexToProduct (complexInv_neg_im_mul_integrable hc hφ.continuous)
  have hl := integrable_complexToProduct (chartLogNorm_mul_integrable hc hφ.continuous)
  rw [← integral_complexToProduct (fun z => chartLogNorm z * fderiv ℝ φ z I),
    ← integral_complexToProduct (fun z : ℂ => (-((z⁻¹).im : ℂ)) * φ z),
    integral_prod _ hd, integral_prod _ hk, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [hd.prod_right_ae, hk.prod_right_ae, hl.prod_right_ae,
    (volume : Measure ℝ).ae_ne 0] with x hdx hkx hlx hx
  exact integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun y => chartLogNorm_hasDerivAt_vertical x y hx)
    (fun y => chartC1_hasDerivAt_vertical hφ x y) hdx hkx hlx

/-- The weak complementary Wirtinger integrand is genuinely integrable. -/
theorem chartLogNorm_mul_localDpartial_integrable {φ : ℂ → ℂ}
    (hc : HasCompactSupport φ) (hφ : ContDiff ℝ 1 φ) :
    Integrable (fun z => chartLogNorm z * localDpartial φ z) volume := by
  have h := ((chartLogNorm_mul_fderiv_integrable hc hφ 1).sub
    ((chartLogNorm_mul_fderiv_integrable hc hφ I).const_mul I)).const_mul (2 : ℂ)⁻¹
  convert h using 1
  funext z
  simp only [localDpartial, Pi.sub_apply]
  ring

/-- The actual distributional identity for the literal logarithm, with the
one-half factor of the original Wirtinger convention. -/
theorem chartLogNorm_mul_localDpartial_integral {φ : ℂ → ℂ}
    (hc : HasCompactSupport φ) (hφ : ContDiff ℝ 1 φ) :
    (∫ z : ℂ, chartLogNorm z * localDpartial φ z) =
      -(2 : ℂ)⁻¹ * (∫ z : ℂ, z⁻¹ * φ z) := by
  have hx := chartLogNorm_mul_fderiv_one_integral hc hφ
  have hy := chartLogNorm_mul_fderiv_I_integral hc hφ
  have hdx := chartLogNorm_mul_fderiv_integrable hc hφ 1
  have hdy := chartLogNorm_mul_fderiv_integrable hc hφ I
  have hkx := complexInv_re_mul_integrable hc hφ.continuous
  have hky := complexInv_neg_im_mul_integrable hc hφ.continuous
  have hfun : (fun z => chartLogNorm z * localDpartial φ z) =
      (fun z => (2 : ℂ)⁻¹ * (chartLogNorm z * fderiv ℝ φ z 1 -
        I * (chartLogNorm z * fderiv ℝ φ z I))) := by
    funext z
    simp only [localDpartial]
    ring
  have hpole : (∫ z : ℂ, z⁻¹ * φ z) =
      (∫ z : ℂ, ((z⁻¹).re : ℂ) * φ z) -
        I * (∫ z : ℂ, (-((z⁻¹).im : ℂ)) * φ z) := by
    rw [← integral_const_mul,
      ← integral_sub hkx (hky.const_mul I)]
    apply integral_congr_ae
    filter_upwards with z
    calc
      z⁻¹ * φ z = (((z⁻¹).re : ℂ) + ((z⁻¹).im : ℂ) * I) * φ z :=
        congrArg (fun a : ℂ => a * φ z) (Complex.re_add_im (z⁻¹)).symm
      _ = _ := by ring
  rw [hfun, integral_const_mul, integral_sub hdx (hdy.const_mul I),
    integral_const_mul, hx, hy, hpole]
  ring

/-- The literal half-Cauchy-pole pairing is a genuine integrable function. -/
theorem chartHalfCauchy_mul_integrable {φ : ℂ → ℂ}
    (hc : HasCompactSupport φ) (hφ : Continuous φ) :
    Integrable (fun z : ℂ => ((2 : ℂ)⁻¹ * z⁻¹) * φ z) volume := by
  have h : Integrable (fun z : ℂ => z⁻¹ * φ z) volume :=
    complexInv_locallyIntegrable.integrable_smul_right_of_hasCompactSupport hφ hc
  simpa only [mul_assoc] using h.const_mul (2 : ℂ)⁻¹

/-- The same weak derivative paired directly with the literal field 1/(2z). -/
theorem chartLogNorm_weakDpartial {φ : ℂ → ℂ}
    (hc : HasCompactSupport φ) (hφ : ContDiff ℝ 1 φ) :
    (∫ z : ℂ, ((2 : ℂ)⁻¹ * z⁻¹) * φ z) =
      -(∫ z : ℂ, chartLogNorm z * localDpartial φ z) := by
  simp_rw [mul_assoc]
  rw [integral_const_mul, chartLogNorm_mul_localDpartial_integral hc hφ]
  ring

/-- The literal logarithm has the actual second-order point charge determined
by the proved Cauchy integral, not by an imposed flux or regular-part field. -/
theorem chartLogNorm_dpartial_dbar_test_integral
    (φ : 𝓓((⊤ : TopologicalSpace.Opens ℂ), ℂ)) :
    (∫ z : ℂ, chartLogNorm z * localDpartial (localDbar φ) z) =
      ((Real.pi : ℂ) / 2) * φ 0 := by
  have hφ : ContDiff ℝ 1 (φ : ℂ → ℂ) := φ.contDiff.of_le (by simp)
  have hd : ContDiff ℝ 1 (localDbar φ) :=
    (chartDbar ⊤ φ).contDiff.of_le (by simp)
  rw [chartLogNorm_mul_localDpartial_integral
    (localDbar_hasCompactSupport φ.hasCompactSupport) hd,
    complexInv_mul_localDbar_integral φ.hasCompactSupport hφ]
  ring

end ArithCoh.Archimedean
