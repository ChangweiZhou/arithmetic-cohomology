module
public import RequestProject.Jorgenson.Degeneration.SpinPlumbingRadialTests
public import RequestProject.Jorgenson.Degeneration.SpinRadialTestSobolev

/-! The genuine Fermi Jacobian identifies the logarithmic unscaled dbar
energy with one quarter of the ORIGINAL closed radial factor energy. -/
@[expose] public noncomputable section
open Set MeasureTheory
open scoped Distributions
namespace ArithCoh.Jorgenson.Degeneration.Spin
open Plumbing Cylinder

theorem plumbingRadialTest_factor_formula (τ : Parameter) (n : ℤ)
    (v : 𝓓(annulusLogStrip τ,ℂ)) (r : ℝ) :
    testFactor (2*Real.pi*(Real.pi / τ.logLength)) (frequency n (1/2))
      (ne_of_gt (mul_pos (mul_pos (by norm_num) Real.pi_pos) (div_pos Real.pi_pos τ.logLength_pos)))
      (plumbingRadialTest τ v) r =
    (1/((Real.pi / τ.logLength)*Real.cosh r) : ℂ) *
      (deriv (v : ℝ → ℂ) (orientedCoordinate (Real.pi / τ.logLength) r) -
        (((n : ℝ)+1/2 : ℝ) : ℂ) * v (orientedCoordinate (Real.pi / τ.logLength) r)) := by
  rw [testFactor_apply]
  have hd : deriv (plumbingRadialTest τ v) r =
      (1/((Real.pi / τ.logLength)*Real.cosh r) : ℂ) *
        deriv (v : ℝ → ℂ) (orientedCoordinate (Real.pi / τ.logLength) r) := by
    simpa only [plumbingRadialTest,Complex.real_smul,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_one] using
      (complexRadialPullback_deriv (div_pos Real.pi_pos τ.logLength_pos).ne' v r _
        ((v.contDiff.differentiable (by simp) _).hasDerivAt)).deriv
  rw [hd]
  change _ - (superpotential _ _ r : ℂ) * v (orientedCoordinate (Real.pi / τ.logLength) r) = _
  unfold superpotential frequency warp
  push_cast
  field_simp

theorem plumbingRadialTest_dbar_energy_integral (τ : Parameter) (n : ℤ)
    (v : 𝓓(annulusLogStrip τ,ℂ)) :
    (∫ s in Ioo (-τ.logLength) 0,
      ‖deriv (v : ℝ → ℂ) s - (((n : ℝ)+1/2 : ℝ) : ℂ) * v s‖ ^ 2 /
        (4 * Collar.lam (Real.pi / τ.logLength) s)) =
      (1/4 : ℝ) * ‖testL2 (testFactor (2*Real.pi*(Real.pi / τ.logLength)) (frequency n (1/2))
        (ne_of_gt (mul_pos (mul_pos (by norm_num) Real.pi_pos) (div_pos Real.pi_pos τ.logLength_pos)))
        (plumbingRadialTest τ v))‖ ^ 2 := by
  have ha : 0 < Real.pi / τ.logLength := div_pos Real.pi_pos τ.logLength_pos
  have hlen : -Real.pi / (Real.pi / τ.logLength) = -τ.logLength := by field_simp
  rw [← hlen,← orientedCoordinate_image ha]
  rw [integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun r _ => (orientedCoordinate_deriv ha.ne' r).hasDerivWithinAt)
    (fun x _ y _ h => (orientedCoordinate_strictMono ha).injective h)]
  rw [Measure.restrict_univ,radialTest_norm_sq_integral,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with r
  rw [abs_of_pos (one_div_pos.mpr (mul_pos ha (Real.cosh_pos r))),smul_eq_mul,
    plumbingRadialTest_factor_formula,oriented_lam ha.ne',norm_mul,mul_pow]
  simp only [norm_div,norm_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    div_pow,one_pow,abs_of_pos Real.pi_pos,abs_of_pos τ.logLength_pos,abs_of_pos (Real.cosh_pos r)]
  ring

theorem realLogRadius_integral (q : ℝ → ℝ) :
    (∫ r in Ioi (0 : ℝ), q (Real.log r) / r) = ∫ s, q s := by
  rw [← Real.range_exp,← image_univ]
  rw [integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun r _ => (Real.hasDerivAt_exp r).hasDerivWithinAt)
    (fun x _ y _ h => Real.exp_injective h)]
  rw [Measure.restrict_univ]
  apply integral_congr_ae
  filter_upwards [] with s
  rw [abs_of_pos (Real.exp_pos s),smul_eq_mul,Real.log_exp]
  field_simp

end ArithCoh.Jorgenson.Degeneration.Spin
