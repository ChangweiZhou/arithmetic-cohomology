module

public import RequestProject.Archimedean.ChartLogNormTranslatedTestPairing
public import Mathlib.Tactic.LinearCombination

/-!
# The genuine cutoff logarithmic parametrix and integral compatibility

The residual identity is derived by expanding products of actual smooth
compact tests and applying the proved first-order weak logarithmic identities.
The positive flat potential has residual +R/(2 pi). A constructed compact test
that is one near the full cutoff support proves integral R = -2 pi.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Set Filter TopologicalSpace
open scoped Topology ContDiff Distributions

namespace ArithCoh.Archimedean

/-- The literal residual-test pairing is exactly the sum of its actual integrable terms. -/
theorem chartLogResidual_test_integral {Ω Υ : Opens ℂ}
    (χ : 𝓓(Ω, ℂ)) (a : ℂ) (φ : 𝓓(Υ, ℂ)) :
    (∫ z, chartLogResidual χ a z * φ z) =
      chartLogNormAtTestPairing a Υ (chartLogTestProduct (chartLaplacian Ω χ) φ) +
      2 * ((∫ z : ℂ, (((z - a)⁻¹).re : ℂ) *
          chartLogTestProduct (chartDirectional Ω 1 χ) φ z) +
        (∫ z : ℂ, (-(((z - a)⁻¹).im : ℂ)) *
          chartLogTestProduct (chartDirectional Ω I χ) φ z)) := by
  have hb := chartLogNormAt_test_integrable a (chartLogTestProduct (chartLaplacian Ω χ) φ)
  have hx := chartReciprocalAt_re_test_integrable a
    (chartLogTestProduct (chartDirectional Ω 1 χ) φ)
  have hy := chartReciprocalAt_neg_im_test_integrable a
    (chartLogTestProduct (chartDirectional Ω I χ) φ)
  have heq : (fun z => chartLogResidual χ a z * φ z) =
      (fun z => chartLogNormAt a z * chartLogTestProduct (chartLaplacian Ω χ) φ z +
        2 * ((((z - a)⁻¹).re : ℂ) * chartLogTestProduct (chartDirectional Ω 1 χ) φ z +
          (-(((z - a)⁻¹).im : ℂ)) * chartLogTestProduct (chartDirectional Ω I χ) φ z)) := by
    funext z
    simp only [chartLogResidual, chartLogTestProduct_apply]
    ring
  have hxy : Integrable (fun z : ℂ =>
      (((z - a)⁻¹).re : ℂ) * chartLogTestProduct (chartDirectional Ω 1 χ) φ z +
        (-(((z - a)⁻¹).im : ℂ)) * chartLogTestProduct (chartDirectional Ω I χ) φ z) volume := by
    simpa only [Pi.add_apply] using hx.add hy
  rw [heq, integral_add hb (hxy.const_mul 2), integral_const_mul, integral_add hx hy] <;> rfl

/-- The full weak product calculation. The logarithm is never differentiated at its pole. -/
theorem chartLogResidual_laplacian_test_identity {Ω Υ : Opens ℂ}
    (χ : 𝓓(Ω, ℂ)) (a : ℂ) (φ : 𝓓(Υ, ℂ)) :
    (∫ z, (χ z * chartLogNormAt a z) * chartLaplacian Υ φ z) =
      (2 * (Real.pi : ℂ)) * χ a * φ a + ∫ z, chartLogResidual χ a z * φ z := by
  have hp := congrArg (chartLogNormAtTestPairing a Υ)
    (chartLogTestProduct_laplacian χ φ)
  simp only [map_add, map_smul, smul_eq_mul,
    chartLogNormAtTestPairing_laplacian, chartLogTestProduct_apply] at hp
  have hx := congrArg (chartLogNormAtTestPairing a Υ)
    (chartLogTestProduct_directional (chartDirectional Ω 1 χ) φ 1)
  simp only [map_add, chartLogNormAtTestPairing_directional_one] at hx
  have hy := congrArg (chartLogNormAtTestPairing a Υ)
    (chartLogTestProduct_directional (chartDirectional Ω I χ) φ I)
  simp only [map_add, chartLogNormAtTestPairing_directional_I] at hy
  have hb := congrArg (chartLogNormAtTestPairing a Υ)
    (chartLogTestProduct_add_left
      (chartDirectional Ω 1 (chartDirectional Ω 1 χ))
      (chartDirectional Ω I (chartDirectional Ω I χ)) φ)
  rw [map_add] at hb
  change chartLogNormAtTestPairing a Υ (chartLogTestProduct (chartLaplacian Ω χ) φ) =
    chartLogNormAtTestPairing a Υ
      (chartLogTestProduct (chartDirectional Ω 1 (chartDirectional Ω 1 χ)) φ) +
    chartLogNormAtTestPairing a Υ
      (chartLogTestProduct (chartDirectional Ω I (chartDirectional Ω I χ)) φ) at hb
  have ht : (∫ z, (χ z * chartLogNormAt a z) * chartLaplacian Υ φ z) =
      chartLogNormAtTestPairing a Υ (chartLogTestProduct χ (chartLaplacian Υ φ)) := by
    apply integral_congr_ae
    filter_upwards with z
    change (χ z * chartLogNormAt a z) * chartLaplacian Υ φ z =
      chartLogNormAt a z * (χ z * chartLaplacian Υ φ z)
    ring
  rw [ht, chartLogResidual_test_integral]
  linear_combination -hp + 2 * hx + 2 * hy - 2 * hb

/-- The constructed cutoff is one at the actual pole, fixing the Dirac coefficient. -/
theorem chartCutoffLogResidual_laplacian_test_identity (Ω : Opens ℂ) (a : ℂ) (ha : a ∈ Ω)
    {Υ : Opens ℂ} (φ : 𝓓(Υ, ℂ)) :
    (∫ z, (chartLogCutoff Ω a ha z * chartLogNormAt a z) * chartLaplacian Υ φ z) =
      (2 * (Real.pi : ℂ)) * φ a + ∫ z, chartCutoffLogResidual Ω a ha z * φ z := by
  have h := chartLogResidual_laplacian_test_identity (chartLogCutoff Ω a ha) a φ
  have hχ : chartLogCutoff Ω a ha a = 1 :=
    (chartLogCutoff_eventuallyEq_one Ω a ha).self_of_nhds
  simpa only [chartCutoffLogResidual, hχ, mul_one] using h

/-- Positive flat normalization: both minus signs cancel, so the residual is +R/(2 pi). -/
theorem chartCutoffNegLogPotential_flat_test_identity (Ω : Opens ℂ) (a : ℂ) (ha : a ∈ Ω)
    {Υ : Opens ℂ} (φ : 𝓓(Υ, ℂ)) :
    (∫ z, chartCutoffNegLogPotential Ω a ha z *
      (-(2 * (Real.pi : ℂ))⁻¹ * chartLaplacian Υ φ z)) =
      φ a + (2 * (Real.pi : ℂ))⁻¹ * (∫ z, chartCutoffLogResidual Ω a ha z * φ z) := by
  have heq : (fun z => chartCutoffNegLogPotential Ω a ha z *
        (-(2 * (Real.pi : ℂ))⁻¹ * chartLaplacian Υ φ z)) =
      (fun z => (2 * (Real.pi : ℂ))⁻¹ *
        ((chartLogCutoff Ω a ha z * chartLogNormAt a z) * chartLaplacian Υ φ z)) := by
    funext z
    simp only [chartCutoffNegLogPotential]
    ring
  rw [heq, integral_const_mul, chartCutoffLogResidual_laplacian_test_identity]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

/-- A genuine compact whole-plane test equal to one near the full cutoff support. -/
def chartLogCompatibilityTest (Ω : Opens ℂ) (a : ℂ) (ha : a ∈ Ω) : 𝓓((⊤ : Opens ℂ), ℂ) :=
  TestFunction.postcompCLM Complex.ofRealCLM
    (chartCompactTargetCutoff ⊤ (tsupport (chartLogCutoff Ω a ha))
      (chartLogCutoff Ω a ha).hasCompactSupport (subset_univ _))

theorem chartLogCompatibilityTest_eventuallyEq_one (Ω : Opens ℂ) (a : ℂ) (ha : a ∈ Ω)
    {z : ℂ} (hz : z ∈ tsupport (chartLogCutoff Ω a ha)) :
    (chartLogCompatibilityTest Ω a ha : ℂ → ℂ) =ᶠ[𝓝 z] 1 := by
  have h := (chartCompactTargetCutoff_eq_one_nhds ⊤ (tsupport (chartLogCutoff Ω a ha))
    (chartLogCutoff Ω a ha).hasCompactSupport (subset_univ _)).filter_mono (nhds_le_nhdsSet hz)
  filter_upwards [h] with w hw
  change (chartCompactTargetCutoff ⊤ (tsupport (chartLogCutoff Ω a ha))
    (chartLogCutoff Ω a ha).hasCompactSupport (subset_univ _) w : ℂ) = 1
  rw [hw, Complex.ofReal_one]

theorem chartLog_testLaplacian_eq_zero_of_eventuallyEq_const {Υ : Opens ℂ}
    (φ : 𝓓(Υ, ℂ)) (z c : ℂ) (hφ : (φ : ℂ → ℂ) =ᶠ[𝓝 z] fun _ => c) :
    chartLaplacian Υ φ z = 0 := by
  have hd : fderiv ℝ (φ : ℂ → ℂ) =ᶠ[𝓝 z] fun _ => 0 := by
    simpa only [fderiv_fun_const] using hφ.fderiv (𝕜 := ℝ)
  have hdd : fderiv ℝ (fderiv ℝ (φ : ℂ → ℂ)) z = 0 := by
    simpa only [fderiv_const_apply] using hd.fderiv_eq (𝕜 := ℝ)
  simp only [chartLog_chartLaplacian_eq_localEuclideanLaplacian,
    localEuclideanLaplacian, hdd, ContinuousLinearMap.zero_apply, add_zero]

/-- The constructed smooth compact residual is genuinely area-integrable. -/
theorem chartCutoffLogResidual_integrable (Ω : Opens ℂ) (a : ℂ) (ha : a ∈ Ω) :
    Integrable (chartCutoffLogResidual Ω a ha) volume :=
  (chartCutoffLogResidual_contDiff Ω a ha).continuous.integrable_of_hasCompactSupport
    (chartCutoffLogResidual_hasCompactSupport Ω a ha)

/-- Compatibility follows from an actual compact test, not from a supplied mean-zero premise. -/
theorem chartCutoffLogResidual_integral (Ω : Opens ℂ) (a : ℂ) (ha : a ∈ Ω) :
    (∫ z, chartCutoffLogResidual Ω a ha z) = -(2 * (Real.pi : ℂ)) := by
  let χ := chartLogCutoff Ω a ha
  let η := chartLogCompatibilityTest Ω a ha
  have hχa : χ a = 1 := (chartLogCutoff_eventuallyEq_one Ω a ha).self_of_nhds
  have haS : a ∈ tsupport χ := subset_closure (by
    change χ a ≠ 0
    rw [hχa]
    exact one_ne_zero)
  have hηa : η a = 1 :=
    (chartLogCompatibilityTest_eventuallyEq_one Ω a ha haS).self_of_nhds
  have hzero : (∫ z, (χ z * chartLogNormAt a z) * chartLaplacian ⊤ η z) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards with z
    change (χ z * chartLogNormAt a z) * chartLaplacian ⊤ η z = 0
    by_cases hz : z ∈ tsupport χ
    · have hη := chartLogCompatibilityTest_eventuallyEq_one Ω a ha hz
      rw [chartLog_testLaplacian_eq_zero_of_eventuallyEq_const η z 1 hη, mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport hz, zero_mul, zero_mul]
  have hres : (∫ z, chartCutoffLogResidual Ω a ha z * η z) =
      ∫ z, chartCutoffLogResidual Ω a ha z := by
    apply integral_congr_ae
    filter_upwards with z
    by_cases hz : z ∈ tsupport χ
    · have hηz : η z = 1 :=
        (chartLogCompatibilityTest_eventuallyEq_one Ω a ha hz).self_of_nhds
      rw [hηz, mul_one]
    · have hRz : chartCutoffLogResidual Ω a ha z = 0 :=
        image_eq_zero_of_notMem_tsupport (fun hR =>
          hz (chartLogResidual_tsupport_subset χ a hR))
      rw [hRz, zero_mul]
  have h := chartCutoffLogResidual_laplacian_test_identity Ω a ha η
  change (∫ z, (χ z * chartLogNormAt a z) * chartLaplacian ⊤ η z) =
    (2 * (Real.pi : ℂ)) * η a + ∫ z, chartCutoffLogResidual Ω a ha z * η z at h
  rw [hzero, hηa, mul_one, hres] at h
  linear_combination -h

/-- The normalized smooth residual has integral -1, matching the positive unit charge. -/
theorem chartCutoffLogResidual_normalized_integral (Ω : Opens ℂ) (a : ℂ) (ha : a ∈ Ω) :
    (∫ z, (2 * (Real.pi : ℂ))⁻¹ * chartCutoffLogResidual Ω a ha z) = -1 := by
  rw [integral_const_mul, chartCutoffLogResidual_integral]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

end ArithCoh.Archimedean
