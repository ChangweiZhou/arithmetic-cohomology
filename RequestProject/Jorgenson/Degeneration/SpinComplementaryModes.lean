module
public import RequestProject.Jorgenson.Degeneration.SpinComplementaryPullback
public import RequestProject.Jorgenson.Degeneration.SpinComplexDolbeaultModes
@[expose] public noncomputable section
namespace ArithCoh.Jorgenson.Degeneration.Spin
open Cylinder ArithCoh.Archimedean
theorem complementary_complexModeCoefficient (n : ℤ) (v : ℝ → ℂ) (w : ℂ) (v' : ℂ)
    (hv : HasDerivAt v v' w.re) :
    chartComplementaryCoefficient (complexModeCoefficient n v) w =
      (v' + (((n : ℝ) + 1 / 2 : ℝ) : ℂ) * v w.re) / 2 *
        angularMode n (1 / 2) (w.im / (2 * Real.pi)) := by
  have hr := hv.hasFDerivAt.comp w Complex.reCLM.hasFDerivAt
  have ht : HasFDerivAt (fun z : ℂ => z.im / (2 * Real.pi))
      ((2 * Real.pi)⁻¹ • Complex.imCLM) w := by
    convert Complex.imCLM.hasFDerivAt.const_smul ((2 * Real.pi)⁻¹) using 1
    funext z
    simp [div_eq_mul_inv, mul_comm]
  have hi := (angularMode_deriv n (1 / 2) (w.im / (2 * Real.pi))).hasFDerivAt.comp w
    ht
  have hd := (hr.mul hi).fderiv
  change fderiv ℝ (complexModeCoefficient n v) w = _ at hd
  rw [chartComplementaryCoefficient, hd]
  simp [frequency]
  field_simp
  ring_nf
  simp
  ring

end ArithCoh.Jorgenson.Degeneration.Spin
