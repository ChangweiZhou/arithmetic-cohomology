module

public import RequestProject.Archimedean.WentworthBilinearDiskGreen
public import RequestProject.Archimedean.WentworthRoundDiskTraceGreen

set_option autoImplicit false

/-! The actual bilinear disk Green theorem in the genuine complex boundary Hilbert space. -/

@[expose] public noncomputable section
namespace ArithCoh.Archimedean.WentworthCollar
open WentworthCircle MeasureTheory

/-- The exact complex pairing of real value and real exterior normal traces. -/
theorem innerNormalTrace_mixed_inner (u v : Plane → ℝ) (hu : ContDiff ℝ 2 u)
    (hv : ContDiff ℝ 2 v)
    (huP : ∀ x, Function.Periodic (fun θ => u (x, θ)) (2 * Real.pi))
    (hvP : ∀ x, Function.Periodic (fun θ => v (x, θ)) (2 * Real.pi))
    (ε : ℝ) (hε : ε ≠ 0) :
    inner ℂ (boundaryTrace u hu huP (Real.log ε)) (innerNormalTrace v hv hvP ε hε) =
      (((2 * Real.pi)⁻¹ * (-ε⁻¹ * mixedNormalFlux u v (2 * Real.pi) (Real.log ε)) : ℝ) : ℂ) := by
  have hi := periodicTrace_inner (fun θ => u (Real.log ε, θ)) (innerNormal v ε)
    (hu.continuous.comp (continuous_const.prodMk continuous_id))
    (innerNormal_continuous hv ε hε) (huP (Real.log ε))
    (innerNormal_periodic hv hvP ε hε)
  change inner ℂ (boundaryTrace u hu huP (Real.log ε))
    (innerNormalTrace v hv hvP ε hε) = _ at hi
  rw [hi]
  have he : (fun θ => u (Real.log ε, θ) * innerNormal v ε θ) =
      fun θ => -ε⁻¹ * mixedFluxX u v (Real.log ε, θ) := by
    funext θ
    rw [innerNormal_eq (hv.differentiable (by norm_num)) ε hε]
    unfold mixedFluxX
    ring
  rw [he, intervalIntegral.integral_const_mul]
  rfl

/-- With the disk orientation, the actual complex H pairing is the real mixed flux
scaled by the physical circumference. -/
theorem roundDiskTrace_mixed_inner (u v : Plane → ℝ) (hu : ContDiff ℝ 2 u)
    (hv : ContDiff ℝ 2 v) (b : ℝ) :
    inner ℂ (roundDiskTrace u hu b) (roundDiskNormalTrace v hv b) =
      (((2 * Real.pi)⁻¹ * ((Real.exp b)⁻¹ *
        mixedNormalFlux (logPullback u) (logPullback v) (2 * Real.pi) b) : ℝ) : ℂ) := by
  unfold roundDiskTrace roundDiskNormalTrace
  rw [inner_neg_right]
  have hi := innerNormalTrace_mixed_inner (logPullback u) (logPullback v)
    (contDiff_logPullback hu) (contDiff_logPullback hv) (logPullback_periodic u)
    (logPullback_periodic v) (Real.exp b) (Real.exp_ne_zero b)
  rw [Real.log_exp] at hi
  rw [hi]
  push_cast
  ring

/-- Exact bilinear Green pairing, now in the actual complex circle Hilbert space. -/
theorem roundDiskTrace_bilinear_green (u v : Plane → ℝ) (hu : ContDiff ℝ 2 u)
    (hv : ContDiff ℝ 2 v) (b : ℝ) :
    (2 * Real.pi * Real.exp b) *
      (inner ℂ (roundDiskTrace u hu b) (roundDiskNormalTrace v hv b)).re =
        ∫ z in roundDisk b, mixedEnergy u v z + u z * laplace v z := by
  rw [roundDiskTrace_mixed_inner, Complex.ofReal_re, roundDisk_bilinear_green hu hv b]
  field_simp [Real.pi_ne_zero, Real.exp_ne_zero]

/-- Symmetry of the genuine normal trace on arbitrary smooth harmonic disk fields. -/
theorem roundDiskTrace_harmonic_symm (u v : Plane → ℝ) (hu : ContDiff ℝ 2 u)
    (hv : ContDiff ℝ 2 v) (b : ℝ)
    (huH : ∀ z ∈ roundDisk b, laplace u z = 0) (hvH : ∀ z ∈ roundDisk b, laplace v z = 0) :
    inner ℂ (roundDiskTrace u hu b) (roundDiskNormalTrace v hv b) =
      inner ℂ (roundDiskTrace v hv b) (roundDiskNormalTrace u hu b) := by
  rw [roundDiskTrace_mixed_inner, roundDiskTrace_mixed_inner,
    roundDisk_harmonic_mixedFlux_symm hu hv b huH hvH]

end ArithCoh.Archimedean.WentworthCollar
end
