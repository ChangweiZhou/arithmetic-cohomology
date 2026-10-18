module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

/-!
# Direct Fourier-mode calculation for the flat-torus differential expression

UNCOMPILED CANDIDATE. These are actual real partial derivatives, not an
operator defined by the desired eigenvalues. For tau = a + i b, the metric
pullback |dx + tau dy|² has inverse coefficient matrix
b⁻² [a²+b², -a; -a, 1]. Its negative Laplacian is defined below by those
second partial derivatives. Arbitrary real frequencies also cover twisted
characters. Descent to the quotient, the closed operator and its spectral
identification, and the Kronecker determinant evaluation remain separate.
-/

@[expose] public noncomputable section

namespace ArithCoh.Jorgenson.ForwardFlatTorus

/-- A genuine complex exponential on the real coordinate plane. -/
def flatPlaneWave (u v x y : ℝ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
    ((u : ℂ) * (x : ℂ) + (v : ℂ) * (y : ℂ)))

def flatFrequency (u : ℝ) : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (u : ℂ)

theorem hasDerivAt_flatPlaneWave_x (u v x y : ℝ) :
    HasDerivAt (fun r : ℝ => flatPlaneWave u v r y)
      (flatFrequency u * flatPlaneWave u v x y) x := by
  have h := (((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (u : ℂ)).add_const
    ((v : ℂ) * (y : ℂ))).const_mul (2 * (Real.pi : ℂ) * Complex.I) |>.cexp
  simpa [flatPlaneWave, flatFrequency, mul_comm, mul_left_comm, mul_assoc] using h

theorem hasDerivAt_flatPlaneWave_y (u v x y : ℝ) :
    HasDerivAt (fun r : ℝ => flatPlaneWave u v x r)
      (flatFrequency v * flatPlaneWave u v x y) y := by
  have h := (((Complex.ofRealCLM.hasDerivAt (x := y)).const_mul (v : ℂ)).const_add
    ((u : ℂ) * (x : ℂ))).const_mul (2 * (Real.pi : ℂ) * Complex.I) |>.cexp
  simpa [flatPlaneWave, flatFrequency, mul_comm, mul_left_comm, mul_assoc] using h

theorem flatPlaneWave_deriv_x (u v x y : ℝ) :
    deriv (fun r : ℝ => flatPlaneWave u v r y) x =
      flatFrequency u * flatPlaneWave u v x y :=
  (hasDerivAt_flatPlaneWave_x u v x y).deriv

theorem flatPlaneWave_deriv_y (u v x y : ℝ) :
    deriv (fun r : ℝ => flatPlaneWave u v x r) y =
      flatFrequency v * flatPlaneWave u v x y :=
  (hasDerivAt_flatPlaneWave_y u v x y).deriv

theorem flatPlaneWave_deriv_xx (u v x y : ℝ) :
    deriv (fun r : ℝ => deriv (fun s : ℝ => flatPlaneWave u v s y) r) x =
      (flatFrequency u) ^ 2 * flatPlaneWave u v x y := by
  simp_rw [flatPlaneWave_deriv_x]
  simpa [pow_two, mul_assoc] using
    ((hasDerivAt_flatPlaneWave_x u v x y).const_mul (flatFrequency u)).deriv

theorem flatPlaneWave_deriv_yy (u v x y : ℝ) :
    deriv (fun r : ℝ => deriv (fun s : ℝ => flatPlaneWave u v x s) r) y =
      (flatFrequency v) ^ 2 * flatPlaneWave u v x y := by
  simp_rw [flatPlaneWave_deriv_y]
  simpa [pow_two, mul_assoc] using
    ((hasDerivAt_flatPlaneWave_y u v x y).const_mul (flatFrequency v)).deriv

theorem flatPlaneWave_deriv_xy (u v x y : ℝ) :
    deriv (fun r : ℝ => deriv (fun s : ℝ => flatPlaneWave u v r s) y) x =
      (flatFrequency v * flatFrequency u) * flatPlaneWave u v x y := by
  simp_rw [flatPlaneWave_deriv_y]
  simpa [mul_assoc] using
    ((hasDerivAt_flatPlaneWave_x u v x y).const_mul (flatFrequency v)).deriv

/-- Translation by one gives the actual character multiplier. -/
theorem flatPlaneWave_add_one_x (u v x y : ℝ) :
    flatPlaneWave u v (x + 1) y =
      flatPlaneWave u v x y * Complex.exp (flatFrequency u) := by
  unfold flatPlaneWave flatFrequency
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem flatPlaneWave_add_one_y (u v x y : ℝ) :
    flatPlaneWave u v x (y + 1) =
      flatPlaneWave u v x y * Complex.exp (flatFrequency v) := by
  unfold flatPlaneWave flatFrequency
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Integer modes are periodic in the first torus coordinate. -/
theorem flatPlaneWave_periodic_x (m n : ℤ) (y : ℝ) :
    Function.Periodic (fun x : ℝ => flatPlaneWave m n x y) 1 := by
  intro x
  change flatPlaneWave m n (x + 1) y = flatPlaneWave m n x y
  rw [flatPlaneWave_add_one_x]
  have h : Complex.exp (flatFrequency (m : ℝ)) = 1 := by
    simpa [flatFrequency, mul_comm, mul_left_comm, mul_assoc] using
      Complex.exp_int_mul_two_pi_mul_I m
  rw [h, mul_one]

/-- Integer modes are periodic in the second torus coordinate. -/
theorem flatPlaneWave_periodic_y (m n : ℤ) (x : ℝ) :
    Function.Periodic (fun y : ℝ => flatPlaneWave m n x y) 1 := by
  intro y
  change flatPlaneWave m n x (y + 1) = flatPlaneWave m n x y
  rw [flatPlaneWave_add_one_y]
  have h : Complex.exp (flatFrequency (n : ℝ)) = 1 := by
    simpa [flatFrequency, mul_comm, mul_left_comm, mul_assoc] using
      Complex.exp_int_mul_two_pi_mul_I n
  rw [h, mul_one]

/-- Literal real-coordinate negative Laplacian for the flat period metric. -/
def flatTorusLaplacian (a b : ℝ) (f : ℝ → ℝ → ℂ) (x y : ℝ) : ℂ :=
  -((b : ℂ) ^ 2)⁻¹ *
    (((a : ℂ) ^ 2 + (b : ℂ) ^ 2) *
        deriv (fun r : ℝ => deriv (fun s : ℝ => f s y) r) x -
      2 * (a : ℂ) * deriv (fun r : ℝ => deriv (fun s : ℝ => f r s) y) x +
        deriv (fun r : ℝ => deriv (fun s : ℝ => f x s) r) y)

/-- The square-completed Fourier eigenvalue; b is the period imaginary part. -/
def flatTorusEigenvalue (a b u v : ℝ) : ℝ :=
  4 * Real.pi ^ 2 / b ^ 2 * ((v - a * u) ^ 2 + (b * u) ^ 2)

/-- Direct differentiation gives the exact eigenfunction equation. -/
theorem flatTorusLaplacian_planeWave (a b u v x y : ℝ) :
    flatTorusLaplacian a b (flatPlaneWave u v) x y =
      (flatTorusEigenvalue a b u v : ℂ) * flatPlaneWave u v x y := by
  unfold flatTorusLaplacian
  rw [flatPlaneWave_deriv_xx, flatPlaneWave_deriv_xy, flatPlaneWave_deriv_yy]
  unfold flatFrequency flatTorusEigenvalue
  push_cast
  ring_nf
  simp [Complex.I_sq]
  <;> ring

/-- Nonzero real frequency has a strictly positive eigenvalue. -/
theorem flatTorusEigenvalue_pos (a b u v : ℝ) (hb : b ≠ 0)
    (huv : u ≠ 0 ∨ v ≠ 0) : 0 < flatTorusEigenvalue a b u v := by
  unfold flatTorusEigenvalue
  apply mul_pos (div_pos (mul_pos (by norm_num) (sq_pos_of_pos Real.pi_pos))
    (sq_pos_of_ne_zero hb))
  by_cases hu : u = 0
  · obtain hu' | hv := huv
    · exact (hu' hu).elim
    · simpa [hu] using sq_pos_of_ne_zero hv
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
      (sq_pos_of_ne_zero (mul_ne_zero hb hu))

end ArithCoh.Jorgenson.ForwardFlatTorus
