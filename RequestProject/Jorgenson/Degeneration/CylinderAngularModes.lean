module

public import RequestProject.Jorgenson.Degeneration.CylinderRadialOperator
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Twisted angular modes on the cylinder

These are actual complex-valued functions of the real angular coordinate,
with their derivatives and deck-transformation law. The half-integral modes
are anti-periodic, and have angular eigenvalue at least π². This identifies
the frequencies in the scalar twisted-cylinder estimates, without asserting
completeness of the modes or a spinor Dolbeault identification.
-/

@[expose] public noncomputable section

namespace ArithCoh.Jorgenson.Degeneration.Cylinder

/-- Unit-modulus angular function with twist α and integer index n. -/
def angularMode (n : ℤ) (α θ : ℝ) : ℂ :=
  Complex.exp ((frequency n α * θ : ℝ) * Complex.I)

theorem angularMode_norm (n : ℤ) (α θ : ℝ) : ‖angularMode n α θ‖ = 1 := by
  rw [angularMode, Complex.norm_exp]
  simp

theorem angularMode_deriv (n : ℤ) (α θ : ℝ) :
    HasDerivAt (angularMode n α)
      (angularMode n α θ * ((frequency n α : ℂ) * Complex.I)) θ := by
  convert ((((hasDerivAt_id θ).const_mul (frequency n α)).ofReal_comp).mul_const
    Complex.I).cexp using 1
  simp [angularMode]

/-- The actual second angular derivative is the mode times -k². -/
theorem angularMode_second_deriv (n : ℤ) (α θ : ℝ) :
    deriv (deriv (angularMode n α)) θ =
      -((frequency n α : ℂ) ^ 2) * angularMode n α θ := by
  have h : deriv (angularMode n α) =
      fun t => angularMode n α t * ((frequency n α : ℂ) * Complex.I) :=
    funext fun t => (angularMode_deriv n α t).deriv
  rw [h]
  convert ((angularMode_deriv n α θ).mul_const ((frequency n α : ℂ) * Complex.I)).deriv using 1
  linear_combination -(angularMode n α θ * (frequency n α : ℂ) ^ 2) * Complex.I_mul_I

/-- The integer part of the frequency makes a full turn. -/
theorem frequency_exp (n : ℤ) (α : ℝ) :
    Complex.exp ((frequency n α : ℂ) * Complex.I) =
      Complex.exp ((2 * Real.pi * α : ℝ) * Complex.I) := by
  have h : (frequency n α : ℂ) * Complex.I =
      (n : ℂ) * (2 * Real.pi * Complex.I) + (2 * Real.pi * α : ℝ) * Complex.I := by
    unfold frequency
    push_cast
    ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]

/-- The deck-transformation law of a section with unitary holonomy exp(2παi). -/
theorem angularMode_translate (n : ℤ) (α θ : ℝ) :
    angularMode n α (θ + 1) =
      angularMode n α θ * Complex.exp ((2 * Real.pi * α : ℝ) * Complex.I) := by
  unfold angularMode
  have h : (frequency n α * (θ + 1) : ℝ) * Complex.I =
      (frequency n α * θ : ℝ) * Complex.I + (frequency n α : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_add, frequency_exp]

/-- Half-integral modes realize the anti-periodic boundary condition. -/
theorem half_mode_antiperiodic (n : ℤ) (θ : ℝ) :
    angularMode n (1 / 2) (θ + 1) = -angularMode n (1 / 2) θ := by
  rw [angularMode_translate]
  have h : (2 * Real.pi * (1 / 2) : ℝ) * Complex.I = (Real.pi : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_pi_mul_I, mul_neg_one]

end ArithCoh.Jorgenson.Degeneration.Cylinder
