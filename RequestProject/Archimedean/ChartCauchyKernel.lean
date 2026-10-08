module

public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-!
# The actual normalized Cauchy kernel and its smooth convolution

The singular function `1 / (π z)` is locally integrable for the ordinary
two-dimensional Lebesgue measure on `ℂ`. The proof uses the actual polar
coordinate change of variables and cancellation of its radial Jacobian.
Convolution with a smooth compactly supported function is therefore smooth,
and its real Fréchet derivative is the integral of the derivative of that
function against this kernel.

This file does not assert the fundamental-solution identity or local
Dolbeault exactness. Those require the separate distributional calculation.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric
open scoped Topology ContDiff Convolution ENNReal

namespace ArithCoh.Archimedean

/-- The singular reciprocal is integrable on every finite disk in the
complex plane, with the totalized value `0⁻¹ = 0` at its single pole. -/
theorem complexInv_integrableOn_ball (R : ℝ) :
    IntegrableOn (fun z : ℂ => z⁻¹) (ball 0 R) volume := by
  refine ⟨measurable_inv.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  let B : Set ℂ := ball 0 R
  let Q : Set (ℝ × ℝ) := Icc 0 R ×ˢ Icc (-Real.pi) Real.pi
  have hQ : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  have hpolar :
      (∫⁻ z in B, ENNReal.ofReal ‖z⁻¹‖) =
        ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 *
          B.indicator (fun z : ℂ => ENNReal.ofReal ‖z⁻¹‖)
            (Complex.polarCoord.symm p) := by
    rw [← lintegral_indicator measurableSet_ball]
    exact (Complex.lintegral_comp_polarCoord_symm _).symm
  change (∫⁻ z in B, ENNReal.ofReal ‖z⁻¹‖) < ⊤
  rw [hpolar]
  have hbound :
      (∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 *
          B.indicator (fun z : ℂ => ENNReal.ofReal ‖z⁻¹‖)
            (Complex.polarCoord.symm p)) ≤
        ∫⁻ p in polarCoord.target, Q.indicator (fun _ => (1 : ℝ≥0∞)) p := by
    apply setLIntegral_mono' polarCoord.open_target.measurableSet
    intro p hp
    have hr : 0 < p.1 := hp.1
    by_cases hz : Complex.polarCoord.symm p ∈ B
    · have hR : p.1 < R := by
        simpa only [B, mem_ball, dist_zero_right, Complex.norm_polarCoord_symm,
          abs_of_pos hr] using hz
      have hpQ : p ∈ Q := ⟨⟨hr.le, hR.le⟩, ⟨hp.2.1.le, hp.2.2.le⟩⟩
      rw [indicator_of_mem hz, indicator_of_mem hpQ, norm_inv,
        Complex.norm_polarCoord_symm, abs_of_pos hr,
        ← ENNReal.ofReal_mul hr.le, mul_inv_cancel₀ hr.ne', ENNReal.ofReal_one]
    · simp only [indicator_of_notMem hz, mul_zero, zero_le]
  apply lt_of_le_of_lt hbound
  apply lt_of_le_of_lt (lintegral_mono' Measure.restrict_le_self (le_refl _))
  simpa only [lintegral_indicator hQ.measurableSet, setLIntegral_const, one_mul]
    using hQ.measure_lt_top (μ := (volume : Measure (ℝ × ℝ)))

/-- The reciprocal is locally integrable for ordinary area measure. -/
theorem complexInv_locallyIntegrable :
    LocallyIntegrable (fun z : ℂ => z⁻¹) volume := by
  intro z
  refine ⟨ball 0 (‖z‖ + 1), isOpen_ball.mem_nhds ?_,
    complexInv_integrableOn_ball (‖z‖ + 1)⟩
  simpa only [mem_ball, dist_zero_right] using lt_add_one ‖z‖

/-- The normalized Cauchy kernel for ordinary complex area measure. -/
def cauchyKernel (z : ℂ) : ℂ := 1 / ((Real.pi : ℂ) * z)

@[simp] theorem cauchyKernel_zero : cauchyKernel 0 = 0 := by
  simp [cauchyKernel]

/-- Local integrability of the actual normalized singular kernel. -/
theorem cauchyKernel_locallyIntegrable : LocallyIntegrable cauchyKernel volume := by
  convert complexInv_locallyIntegrable.smul ((Real.pi : ℂ)⁻¹) using 1
  funext z
  simp only [cauchyKernel, one_div, mul_inv_rev, Pi.smul_apply, smul_eq_mul,
    mul_comm]

/-- The actual Cauchy transform, using the ordinary Lebesgue integral. -/
def cauchyTransform (f : ℂ → ℂ) : ℂ → ℂ :=
  cauchyKernel ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] f

theorem cauchyTransform_apply (f : ℂ → ℂ) (z : ℂ) :
    cauchyTransform f z = ∫ ζ : ℂ, cauchyKernel ζ * f (z - ζ) := rfl

/-- The defining integral exists at every point for a continuous compactly
supported right-hand side. -/
theorem cauchyTransform_integrable {f : ℂ → ℂ}
    (hf : HasCompactSupport f) (hcont : Continuous f) (z : ℂ) :
    Integrable (fun ζ : ℂ => cauchyKernel ζ * f (z - ζ)) volume :=
  hf.convolutionExists_right (ContinuousLinearMap.mul ℝ ℂ)
    cauchyKernel_locallyIntegrable hcont z

/-- Smoothness comes from differentiating the compactly supported input. -/
theorem cauchyTransform_contDiff {f : ℂ → ℂ} {n : ℕ∞}
    (hf : HasCompactSupport f) (hcont : ContDiff ℝ n f) :
    ContDiff ℝ n (cauchyTransform f) :=
  hf.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℂ)
    cauchyKernel_locallyIntegrable hcont

/-- The actual real Fréchet derivative of the Cauchy transform. -/
theorem cauchyTransform_hasFDerivAt {f : ℂ → ℂ}
    (hf : HasCompactSupport f) (hcont : ContDiff ℝ 1 f) (z : ℂ) :
    HasFDerivAt (cauchyTransform f)
      ((cauchyKernel ⋆[(ContinuousLinearMap.mul ℝ ℂ).precompR ℂ, volume]
        fderiv ℝ f) z) z :=
  hf.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℂ)
    cauchyKernel_locallyIntegrable hcont z

/-- Evaluating the real Fréchet derivative at a tangent vector gives the
literal integral against the input's derivative at that vector. -/
theorem cauchyTransform_fderiv_apply {f : ℂ → ℂ}
    (hf : HasCompactSupport f) (hcont : ContDiff ℝ 1 f) (z v : ℂ) :
    fderiv ℝ (cauchyTransform f) z v =
      ∫ ζ : ℂ, cauchyKernel ζ * fderiv ℝ f (z - ζ) v := by
  rw [(cauchyTransform_hasFDerivAt hf hcont z).fderiv,
    convolution_precompR_apply (ContinuousLinearMap.mul ℝ ℂ)
      cauchyKernel_locallyIntegrable (hf.fderiv ℝ)
      (hcont.continuous_fderiv one_ne_zero)]
  rfl

end ArithCoh.Archimedean
