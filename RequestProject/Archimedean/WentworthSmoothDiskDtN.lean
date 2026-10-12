module

public import RequestProject.Archimedean.WentworthBilinearDiskTrace
public import RequestProject.Archimedean.WentworthDiskModePartTrace
public import RequestProject.Archimedean.WentworthCollarSmoothDomain

set_option autoImplicit false

/-!
# Actual smooth harmonic disk normal data equal the maximal Fourier multiplier

For an arbitrary original globally C² real Cartesian field, harmonic on the
round disk, bilinear Green against the actual real and imaginary disk modes
proves the full signed Fourier coefficient law. The boundary trace belongs
to the maximal |V| domain by the previously proved genuine smooth trace theorem.
No Fourier normal-derivative law or DtN symmetry is assumed.
-/

@[expose] public noncomputable section
namespace ArithCoh.Archimedean.WentworthCollar
open WentworthCircle MeasureTheory

/-- Real boundary fields have a symmetric complex pairing, with zero imaginary part. -/
theorem roundDiskTrace_inner_symm (u v : Plane → ℝ) (hu : ContDiff ℝ 2 u)
    (hv : ContDiff ℝ 2 v) (b : ℝ) :
    inner ℂ (roundDiskTrace u hu b) (roundDiskTrace v hv b) =
      inner ℂ (roundDiskTrace v hv b) (roundDiskTrace u hu b) := by
  unfold roundDiskTrace boundaryTrace
  rw [periodicTrace_inner, periodicTrace_inner]
  congr 2
  apply intervalIntegral.integral_congr
  intro θ _
  exact mul_comm _ _

/-- Each genuine real disk-mode component tests the actual smooth harmonic normal trace. -/
theorem inner_modePartH_normal (u : Plane → ℝ) (hu : ContDiff ℝ 2 u) (b : ℝ)
    (huH : ∀ z ∈ roundDisk b, laplace u z = 0) (L : ℂ →L[ℝ] ℝ) (n : ℤ) :
    inner ℂ (modePartH L n) (roundDiskNormalTrace u hu b) =
      (((frequency n / Real.exp b : ℝ) : ℂ)) * inner ℂ (modePartH L n) (roundDiskTrace u hu b) := by
  have h := roundDiskTrace_harmonic_symm u (diskModePart L n (Real.exp b)) hu
    (diskModePart_contDiff L n (Real.exp b)) b huH
    (fun z _ => diskModePart_laplace L n (Real.exp b) z)
  rw [roundDiskNormalTrace_diskModePart, roundDiskTrace_diskModePart, inner_smul_right] at h
  have hs := roundDiskTrace_inner_symm u (diskModePart L n (Real.exp b)) hu
    (diskModePart_contDiff L n (Real.exp b)) b
  rw [roundDiskTrace_diskModePart] at hs
  rw [hs] at h
  exact h.symm

/-- The actual outward normal derivative has coefficient |n|/radius times the actual value.
This includes the zero mode and both positive and negative frequencies. -/
theorem coeff_roundDiskNormalTrace (u : Plane → ℝ) (hu : ContDiff ℝ 2 u) (b : ℝ)
    (huH : ∀ z ∈ roundDisk b, laplace u z = 0) (n : ℤ) :
    coeff (roundDiskNormalTrace u hu b) n =
      (((frequency n / Real.exp b : ℝ) : ℂ)) * coeff (roundDiskTrace u hu b) n := by
  have hr := inner_modePartH_normal u hu b huH Complex.reCLM n
  have hi := inner_modePartH_normal u hu b huH Complex.imCLM n
  have hm : inner ℂ (mode n) (roundDiskNormalTrace u hu b) =
      (((frequency n / Real.exp b : ℝ) : ℂ)) * inner ℂ (mode n) (roundDiskTrace u hu b) := by
    rw [← modePartH_re_add_im n]
    simp only [inner_add_left, inner_smul_left, hr, hi]
    ring
  simpa only [coeff, transform, mode, HilbertBasis.repr_apply_apply] using hm

/-- Membership in the maximal Fourier domain is produced by actual boundary smoothness. -/
theorem roundDiskTrace_mem_absDDomain (u : Plane → ℝ) (hu : ContDiff ℝ 2 u) (b : ℝ) :
    roundDiskTrace u hu b ∈ absDDomain :=
  boundaryTrace_mem_absDDomain (logPullback u) (contDiff_logPullback hu) (logPullback_periodic u) b

/-- Wentworth's scaled disk DtN law for every actual smooth real harmonic disk field,
not only a Fourier mode or a supplied graph element. -/
theorem roundDiskNormalTrace_scaled_eq_absD (u : Plane → ℝ) (hu : ContDiff ℝ 2 u) (b : ℝ)
    (huH : ∀ z ∈ roundDisk b, laplace u z = 0) :
    (Real.exp b : ℂ) • roundDiskNormalTrace u hu b =
      absD ⟨roundDiskTrace u hu b, roundDiskTrace_mem_absDDomain u hu b⟩ := by
  apply coeff_ext
  intro n
  rw [coeff_smul, coeff_absD, coeff_roundDiskNormalTrace u hu b huH]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero b)]

/-- The normal trace's constant Fourier coefficient vanishes by geometry,
without imposing zero average on the original boundary value. -/
theorem roundDiskNormalTrace_mean_zero (u : Plane → ℝ) (hu : ContDiff ℝ 2 u) (b : ℝ)
    (huH : ∀ z ∈ roundDisk b, laplace u z = 0) :
    coeff (roundDiskNormalTrace u hu b) 0 = 0 := by
  rw [coeff_roundDiskNormalTrace u hu b huH]
  simp only [frequency_zero, zero_div, Complex.ofReal_zero, zero_mul]

end ArithCoh.Archimedean.WentworthCollar
end
