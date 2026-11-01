module
public import RequestProject.Jorgenson.Degeneration.SpinFermiSecondOrderCoefficient
@[expose] public noncomputable section
namespace ArithCoh.Jorgenson.Degeneration.Spin
open Cylinder

theorem collarSecondOrder_fermi (τ : Plumbing.Parameter) (n : ℤ)
    (v v₁ v₂ : ℝ → ℂ) (hv : ∀ s, HasDerivAt v (v₁ s) s)
    (hv₁ : ∀ s, HasDerivAt v₁ (v₂ s) s) (r φ : ℝ) :
    weightedSecondOrderCoefficient
      (fun z => (Plumbing.modelDensity τ z.re : ℂ))
      (fun z => (logFrameMetric (Real.pi/τ.logLength) z.re : ℂ))
      (complexModeCoefficient n v)
      ((orientedCoordinate (Real.pi/τ.logLength) r : ℂ) + (φ : ℂ)*Complex.I) =
      (-deriv (deriv (complexRadialPullback (Real.pi/τ.logLength) v)) r +
        (radialPotential (2*Real.pi*(Real.pi/τ.logLength)) (frequency n (1/2)) r : ℂ) *
          complexRadialPullback (Real.pi/τ.logLength) v r) *
        angularMode n (1/2) (φ/(2*Real.pi)) := by
  let a := Real.pi/τ.logLength
  have ha : a ≠ 0 := div_ne_zero Real.pi_ne_zero τ.logLength_pos.ne'
  have hd : deriv v = v₁ := funext (fun s => (hv s).deriv)
  have h := collarSecondOrder_mode τ n v
    ((orientedCoordinate a r : ℂ) + (φ : ℂ)*Complex.I)
    (fun s => (hv s).differentiableAt) (v₂ (orientedCoordinate a r))
    (by simpa only [hd, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
      using hv₁ (orientedCoordinate a r))
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero,
    Complex.add_im, Complex.mul_im, mul_one, zero_add] at h
  rw [h]
  change (_ : ℂ) * angularMode n (1/2) (φ/(2*Real.pi)) = _
  congr 1
  unfold Plumbing.modelDensity
  rw [fermiSecondOrder_coefficient ha]
  rw [(complexRadialPullback_second_derivative ha v v₁ v₂ hv hv₁ r).deriv, hd]
  rfl
end ArithCoh.Jorgenson.Degeneration.Spin
