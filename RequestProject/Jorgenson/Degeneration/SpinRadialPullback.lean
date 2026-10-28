module

public import RequestProject.Jorgenson.Degeneration.SpinDolbeaultEnergy

/-! # Actual radial pullback of the spin Dolbeault energy

The coordinate change s=s(r) has ds/dr=1/λ. Pulling the literal localDbar
energy and mass back along it gives the Lebesgue radial mass |v|² and
energy |v′−k/f v|², with f=2πa cosh r and k=2π(n+1/2). The common factor
2π from integration in the angular coordinate cancels in the quotient.
-/

@[expose] public noncomputable section

namespace ArithCoh.Jorgenson.Degeneration.Spin

open Cylinder

/-- The actual coefficient composed with the oriented collar coordinate. -/
def radialPullback (a : ℝ) (u : ℝ → ℝ) (r : ℝ) : ℝ := u (orientedCoordinate a r)

theorem radialPullback_deriv {a : ℝ} (ha : a ≠ 0) (u : ℝ → ℝ) (r u' : ℝ)
    (hu : HasDerivAt u u' (orientedCoordinate a r)) :
    HasDerivAt (radialPullback a u) (u' / (a * Real.cosh r)) r := by
  convert hu.comp r (orientedCoordinate_deriv ha r) using 1
  ring

/-- Pullback of the literal spin energy, including the radial Jacobian. -/
def fermiSpinEnergy (a : ℝ) (n : ℤ) (u : ℝ → ℝ) (r φ : ℝ) : ℝ :=
  logSpinEnergy a n u ((orientedCoordinate a r : ℂ) + (φ : ℂ) * Complex.I) *
    deriv (orientedCoordinate a) r

/-- Exact first-order separated spin energy from the genuine Dolbeault energy. -/
theorem fermiSpinEnergy_factor {a : ℝ} (ha : 0 < a) (n : ℤ) (u : ℝ → ℝ)
    (r φ u' : ℝ) (hu : HasDerivAt u u' (orientedCoordinate a r)) :
    fermiSpinEnergy a n u r φ =
      (deriv (radialPullback a u) r -
        frequency n (1 / 2) / warp (2 * Real.pi * a) r * radialPullback a u r) ^ 2 := by
  unfold fermiSpinEnergy
  rw [logSpinEnergy_factor a n u _ u' (by simpa using hu)]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
  rw [oriented_frameMetric ha.ne', (orientedCoordinate_deriv ha.ne' r).deriv,
    (radialPullback_deriv ha.ne' u r u' hu).deriv]
  unfold radialPullback frequency warp
  field_simp

/-- The corresponding actual spin mass pulls back to ordinary radial mass. -/
theorem fermiSpinMass {a : ℝ} (ha : 0 < a) (n : ℤ) (u : ℝ → ℝ) (r φ : ℝ) :
    (logFrameMetric a (orientedCoordinate a r) *
      Collar.lam a (orientedCoordinate a r) ^ 2 *
      ‖modeCoefficient n u ((orientedCoordinate a r : ℂ) + (φ : ℂ) * Complex.I)‖ ^ 2) *
        deriv (orientedCoordinate a) r = radialPullback a u r ^ 2 := by
  rw [modeCoefficient_norm]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
  rw [oriented_frameMetric ha.ne', oriented_lam ha.ne',
    (orientedCoordinate_deriv ha.ne' r).deriv]
  unfold radialPullback
  field_simp

end ArithCoh.Jorgenson.Degeneration.Spin
