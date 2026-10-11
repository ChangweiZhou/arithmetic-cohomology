module

public import RequestProject.Archimedean.WentworthBilinearDiskTrace
public import RequestProject.Archimedean.WentworthDiskModePartTrace

set_option autoImplicit false

/-! The genuine zero Fourier coefficient of a smooth disk normal is the
actual disk integral of its Cartesian Laplacian, with exact circumference.
No harmonicity or zero-average boundary value is assumed for this identity. -/
@[expose] public noncomputable section
namespace ArithCoh.Archimedean.WentworthCollar
open WentworthCircle MeasureTheory

theorem roundDiskTrace_one_eq_mode_zero (b : ℝ) :
    roundDiskTrace (fun _ : Plane => (1 : ℝ)) contDiff_const b = mode 0 := by
  have him : modePartH Complex.imCLM 0 = 0 := by
    have hm : modePartBoundaryMap Complex.imCLM 0 = 0 := by
      ext θ
      simp [modePartBoundaryMap, fourier_zero]
    rw [modePartH, hm, map_zero]
  have hre : modePartH Complex.reCLM 0 = mode 0 := by
    simpa only [him, smul_zero, add_zero] using modePartH_re_add_im 0
  have hd : diskModePart Complex.reCLM 0 (Real.exp b) = fun _ : Plane => (1 : ℝ) := by
    funext p
    simp [diskModePart, diskMode, Function.comp_apply]
  have ht := roundDiskTrace_diskModePart Complex.reCLM 0 b
  simpa only [hd, hre] using ht

/-- Actual divergence/zero-mode identity derived from the full bilinear disk
Green theorem with the genuine constant-one test. -/
theorem roundDiskNormalTrace_coeff_zero_eq_integral_laplace
    (u : Plane → ℝ) (hu : ContDiff ℝ 2 u) (b : ℝ) :
    coeff (roundDiskNormalTrace u hu b) 0 =
      (((2 * Real.pi)⁻¹ * ((Real.exp b)⁻¹ * ∫ p in roundDisk b, laplace u p) : ℝ) : ℂ) := by
  have hi := roundDiskTrace_mixed_inner (fun _ : Plane => (1 : ℝ)) u contDiff_const hu b
  rw [roundDiskTrace_one_eq_mode_zero] at hi
  have hg : mixedNormalFlux (logPullback (fun _ : Plane => (1 : ℝ))) (logPullback u)
      (2 * Real.pi) b = ∫ p in roundDisk b, laplace u p := by
    rw [← roundDisk_bilinear_green contDiff_const hu b]
    simp [mixedEnergy, dx, dy]
  rw [hg] at hi
  simpa only [coeff, transform, mode, HilbertBasis.repr_apply_apply] using hi

/-- Vanishing of the actual Laplacian bulk gives the normal zero mode,
without imposing any condition on the boundary value's mean. -/
theorem roundDiskNormalTrace_mean_zero_of_integral_laplace_zero
    (u : Plane → ℝ) (hu : ContDiff ℝ 2 u) (b : ℝ)
    (hz : (∫ p in roundDisk b, laplace u p) = 0) :
    coeff (roundDiskNormalTrace u hu b) 0 = 0 := by
  rw [roundDiskNormalTrace_coeff_zero_eq_integral_laplace u hu b, hz]
  simp only [mul_zero, Complex.ofReal_zero]

end ArithCoh.Archimedean.WentworthCollar
end
