module

public import RequestProject.Archimedean.WentworthDiskGreen
public import RequestProject.Archimedean.WentworthCollarExteriorGreen

set_option autoImplicit false

/-!
# The actual disk Green identity in Wentworth's circle L² normalization

The value trace is the genuine quotient-circle trace of the Cartesian field.
The disk's normal trace reverses the already-constructed exterior inner normal.
The radius exp b and probability-Haar factor 2π are retained exactly.
-/

@[expose] public noncomputable section
namespace ArithCoh.Archimedean.WentworthCollar
open WentworthCircle MeasureTheory

/-- The actual Cartesian field's boundary value in H = L²(dθ/(2π); ℂ). -/
def roundDiskTrace (u : Plane → ℝ) (hu : ContDiff ℝ 2 u) (b : ℝ) : H :=
  boundaryTrace (logPullback u) (contDiff_logPullback hu) (logPullback_periodic u) b

/-- The disk's outward normal is the negative of the exterior domain's inner normal. -/
def roundDiskNormalTrace (u : Plane → ℝ) (hu : ContDiff ℝ 2 u) (b : ℝ) : H :=
  -innerNormalTrace (logPullback u) (contDiff_logPullback hu) (logPullback_periodic u)
    (Real.exp b) (Real.exp_ne_zero b)

/-- Actual circle pairing equals the geometric flux, with full arc-length factor. -/
theorem roundDiskNormalTrace_pairing (u : Plane → ℝ) (hu : ContDiff ℝ 2 u) (b : ℝ) :
    (2 * Real.pi * Real.exp b) *
      (inner ℂ (roundDiskTrace u hu b) (roundDiskNormalTrace u hu b)).re =
        normalFlux (logPullback u) (2 * Real.pi) b := by
  have h := innerNormalTrace_pairing (logPullback u) (contDiff_logPullback hu)
    (logPullback_periodic u) (Real.exp b) (Real.exp_ne_zero b)
  rw [Real.log_exp] at h
  unfold roundDiskTrace roundDiskNormalTrace
  rw [inner_neg_right, Complex.neg_re, mul_neg, h, neg_neg]

/-- The actual full-disk Green theorem now belongs to the genuine boundary H space. -/
theorem roundDiskNormalTrace_green (u : Plane → ℝ) (hu : ContDiff ℝ 2 u) (b : ℝ) :
    (2 * Real.pi * Real.exp b) *
      (inner ℂ (roundDiskTrace u hu b) (roundDiskNormalTrace u hu b)).re =
        ∫ z in roundDisk b, energy u z + u z * laplace u z := by
  rw [roundDiskNormalTrace_pairing, roundDisk_green hu b]

/-- Genuine harmonic disk data have positive normal pairing by their actual area energy. -/
theorem roundDiskNormalTrace_energy (u : Plane → ℝ) (hu : ContDiff ℝ 2 u) (b : ℝ)
    (hharm : ∀ z ∈ roundDisk b, laplace u z = 0) :
    (2 * Real.pi * Real.exp b) *
      (inner ℂ (roundDiskTrace u hu b) (roundDiskNormalTrace u hu b)).re =
        ∫ z in roundDisk b, energy u z := by
  rw [roundDiskNormalTrace_pairing, roundDisk_harmonic_energy hu b hharm]

theorem roundDiskNormalTrace_nonneg (u : Plane → ℝ) (hu : ContDiff ℝ 2 u) (b : ℝ)
    (hharm : ∀ z ∈ roundDisk b, laplace u z = 0) :
    0 ≤ (inner ℂ (roundDiskTrace u hu b) (roundDiskNormalTrace u hu b)).re := by
  have h := roundDiskNormalTrace_pairing u hu b
  have hf := roundDisk_harmonic_flux_nonneg hu b hharm
  have hc : 0 < 2 * Real.pi * Real.exp b := by positivity
  nlinarith

end ArithCoh.Archimedean.WentworthCollar
end
