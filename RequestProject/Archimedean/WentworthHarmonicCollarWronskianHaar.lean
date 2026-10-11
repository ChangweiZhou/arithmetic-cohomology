module

public import RequestProject.Archimedean.WentworthHarmonicCollarWronskian
public import RequestProject.Archimedean.WentworthBilinearDiskTrace

set_option autoImplicit false

/-!
# Exact geometric probability-Haar L² Wronskian and physical radius factor

Both existing real round-disk traces and normal traces are used.
Multiplication by exp(t) removes the radial Jacobian; no 2π
normalization is suppressed or supplied as an extra hypothesis.
-/
@[expose] public noncomputable section
namespace ArithCoh.Archimedean.WentworthCollar
open WentworthCircle MeasureTheory Set

theorem roundAnnulus_harmonic_HaarWronskian_const
    (u v : Plane → ℝ) (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (a b : ℝ) (hab : a ≤ b)
    (huH : ∀ z ∈ roundAnnulus a b, laplace u z = 0)
    (hvH : ∀ z ∈ roundAnnulus a b, laplace v z = 0) :
    Real.exp b *
      ((inner ℂ (roundDiskTrace u hu b) (roundDiskNormalTrace v hv b)).re -
       (inner ℂ (roundDiskTrace v hv b) (roundDiskNormalTrace u hu b)).re) =
    Real.exp a *
      ((inner ℂ (roundDiskTrace u hu a) (roundDiskNormalTrace v hv a)).re -
       (inner ℂ (roundDiskTrace v hv a) (roundDiskNormalTrace u hu a)).re) := by
  have hW := roundAnnulus_harmonic_mixedWronskian_const
    u v hu hv a b hab huH hvH
  have hPair (t : ℝ) :
      Real.exp t *
        ((inner ℂ (roundDiskTrace u hu t) (roundDiskNormalTrace v hv t)).re -
         (inner ℂ (roundDiskTrace v hv t) (roundDiskNormalTrace u hu t)).re) =
      (2 * Real.pi)⁻¹ *
        (mixedNormalFlux (logPullback u) (logPullback v) (2 * Real.pi) t -
         mixedNormalFlux (logPullback v) (logPullback u) (2 * Real.pi) t) := by
    rw [roundDiskTrace_mixed_inner, roundDiskTrace_mixed_inner]
    simp only [Complex.ofReal_re]
    field_simp [Real.pi_ne_zero, Real.exp_ne_zero t]
    <;> ring
  rw [hPair b, hPair a, hW]

end ArithCoh.Archimedean.WentworthCollar
end
