module

public import RequestProject.Jorgenson.Degeneration.SpinComplexDolbeaultModes
public import RequestProject.Jorgenson.Degeneration.SpinRadialPullback

/-! # Complex spin Dolbeault energy under the actual oriented Fermi pullback -/

@[expose] public noncomputable section

namespace ArithCoh.Jorgenson.Degeneration.Spin

open Cylinder ArithCoh.Archimedean

def complexRadialPullback (a : ℝ) (u : ℝ → ℂ) (r : ℝ) : ℂ :=
  u (orientedCoordinate a r)

theorem complexRadialPullback_deriv {a : ℝ} (ha : a ≠ 0)
    (u : ℝ → ℂ) (r : ℝ) (u' : ℂ)
    (hu : HasDerivAt u u' (orientedCoordinate a r)) :
    HasDerivAt (complexRadialPullback a u) ((1 / (a * Real.cosh r)) • u') r :=
  hu.scomp r (orientedCoordinate_deriv ha r)

/-- The literal Dolbeault energy density, including the genuine radial Jacobian. -/
def complexFermiSpinEnergy (a : ℝ) (n : ℤ) (u : ℝ → ℂ) (r φ : ℝ) : ℝ :=
  (4 * logFrameMetric a (orientedCoordinate a r) *
    ‖localDbar (complexModeCoefficient n u)
      ((orientedCoordinate a r : ℂ) + (φ : ℂ) * Complex.I)‖ ^ 2) *
        deriv (orientedCoordinate a) r

/-- The actual complex spin energy is exactly the separated radial factor norm. -/
theorem complexFermiSpinEnergy_factor {a : ℝ} (ha : 0 < a) (n : ℤ)
    (u : ℝ → ℂ) (r φ : ℝ) (u' : ℂ)
    (hu : HasDerivAt u u' (orientedCoordinate a r)) :
    complexFermiSpinEnergy a n u r φ =
      ‖deriv (complexRadialPullback a u) r -
        (frequency n (1 / 2) / warp (2 * Real.pi * a) r : ℂ) *
          complexRadialPullback a u r‖ ^ 2 := by
  have hN := localDbar_complexMode_norm n u
    ((orientedCoordinate a r : ℂ) + (φ : ℂ) * Complex.I) u' (by simpa using hu)
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero] at hN
  have hf : deriv (complexRadialPullback a u) r -
      (frequency n (1 / 2) / warp (2 * Real.pi * a) r : ℂ) *
        complexRadialPullback a u r =
      (1 / (a * Real.cosh r) : ℂ) *
        (u' - (((n : ℝ) + 1 / 2 : ℝ) : ℂ) * u (orientedCoordinate a r)) := by
    rw [(complexRadialPullback_deriv ha.ne' u r u' hu).deriv]
    simp only [complexRadialPullback, frequency, warp, Complex.real_smul]
    push_cast
    field_simp
  rw [hf, norm_mul, mul_pow]
  simp only [norm_div, norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    ← abs_mul, div_pow, sq_abs, one_pow]
  unfold complexFermiSpinEnergy
  rw [oriented_frameMetric ha.ne', (orientedCoordinate_deriv ha.ne' r).deriv]
  calc
    _ = (1 / (a * Real.cosh r)) ^ 2 *
        (4 * ‖localDbar (complexModeCoefficient n u)
          ((orientedCoordinate a r : ℂ) + (φ : ℂ) * Complex.I)‖ ^ 2) := by ring
    _ = _ := by rw [hN]; ring

/-- The genuine complex spin mass density becomes ordinary radial mass. -/
theorem complexFermiSpinMass {a : ℝ} (ha : 0 < a) (n : ℤ)
    (u : ℝ → ℂ) (r φ : ℝ) :
    (logFrameMetric a (orientedCoordinate a r) *
      Collar.lam a (orientedCoordinate a r) ^ 2 *
      ‖complexModeCoefficient n u
        ((orientedCoordinate a r : ℂ) + (φ : ℂ) * Complex.I)‖ ^ 2) *
        deriv (orientedCoordinate a) r = ‖complexRadialPullback a u r‖ ^ 2 := by
  rw [complexModeCoefficient, norm_mul, angularMode_norm, mul_one]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
  rw [oriented_frameMetric ha.ne', oriented_lam ha.ne',
    (orientedCoordinate_deriv ha.ne' r).deriv]
  unfold complexRadialPullback
  field_simp

end ArithCoh.Jorgenson.Degeneration.Spin
