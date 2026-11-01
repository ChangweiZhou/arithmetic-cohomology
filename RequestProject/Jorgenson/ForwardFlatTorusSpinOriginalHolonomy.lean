module

public import RequestProject.Jorgenson.ForwardFlatTorusSpinHalfSpectrum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-!
# Actual half-characteristic flat-spin holonomy, not merely shifted eigenvalues

The previously constructed half-shifted eigenfunctions for the original
differential expression must satisfy the defining character transition
of the original elliptic spin local system. The missing identification
is geometric even before any theta regularization: for epsilon,delta
in {0,1}, f(x+1,y)=(-1)^epsilon f(x,y) and
f(x,y+1)=(-1)^delta f(x,y).

These are now derived from the *actual complex exponential plane
waves*, using the existing periodic integer phase and exp(pi*i)=-1.
The ±1 multipliers are not installed as free flat-bundle fields.

This proves the generator transformation of the Floquet modes.
It does not yet construct the global Hilbert completion, spin
Dirac/Dolbeault operator, twisted determinant, or its Quillen metric.
These identities include both positive and negative lattice turns.
-/

@[expose] public noncomputable section

namespace ArithCoh.Jorgenson.ForwardFlatTorus

/-- Actual character value associated with a Boolean half twist. -/
def halfSpinHolonomy (ε : Bool) : ℂ :=
  if ε then -1 else 1

theorem halfSpinHolonomy_sq (ε : Bool) :
    halfSpinHolonomy ε ^ 2 = 1 := by
  cases ε <;> norm_num [halfSpinHolonomy]

theorem halfSpinHolonomy_ne_zero (ε : Bool) :
    halfSpinHolonomy ε ≠ 0 := by
  cases ε <;> norm_num [halfSpinHolonomy]

/-- The original complex exponential of a half-integer frequency
is the genuine ±1 spin character. -/
theorem spinHalfFrequency_exp_character (ε : Bool) (m : ℤ) :
    Complex.exp (flatFrequency (spinHalfFrequencyX ε m)) =
      halfSpinHolonomy ε := by
  cases ε
  · simpa [halfSpinHolonomy, spinHalfFrequencyX, halfTwist,
      flatFrequency, mul_comm, mul_left_comm, mul_assoc] using
      Complex.exp_int_mul_two_pi_mul_I m
  · change Complex.exp (flatFrequency ((m : ℝ) + 1 / 2)) = (-1 : ℂ)
    have hsplit :
      flatFrequency ((m : ℝ) + (1 / 2 : ℝ)) =
        (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) +
          (Real.pi : ℂ) * Complex.I := by
      unfold flatFrequency
      push_cast
      ring
    rw [hsplit, Complex.exp_add,
      Complex.exp_int_mul_two_pi_mul_I,
      Complex.exp_pi_mul_I]
    norm_num [halfSpinHolonomy]

theorem spinHalfFrequencyY_exp_character (δ : Bool) (n : ℤ) :
    Complex.exp (flatFrequency (spinHalfFrequencyY δ n)) =
      halfSpinHolonomy δ := by
  simpa only [spinHalfFrequencyY, spinHalfFrequencyX] using
    spinHalfFrequency_exp_character δ n

/-- The REAL originally differentiated eigenfunction has the
correct spin-character boundary condition along the first lattice
generator. The twisted phase is a mathematical consequence. -/
theorem spinHalfPlaneWave_x_holonomy
    (ε δ : Bool) (m n : ℤ) (x y : ℝ) :
    spinHalfPlaneWave ε δ m n (x+1) y =
      halfSpinHolonomy ε * spinHalfPlaneWave ε δ m n x y := by
  unfold spinHalfPlaneWave
  rw [flatPlaneWave_add_one_x,
    spinHalfFrequency_exp_character ε m]
  ring

/-- The second primitive period carries the independently
specified delta-half-character. -/
theorem spinHalfPlaneWave_y_holonomy
    (ε δ : Bool) (m n : ℤ) (x y : ℝ) :
    spinHalfPlaneWave ε δ m n x (y+1) =
      halfSpinHolonomy δ * spinHalfPlaneWave ε δ m n x y := by
  unfold spinHalfPlaneWave
  rw [flatPlaneWave_add_one_y,
    spinHalfFrequencyY_exp_character δ n]
  ring

/-- Each half-spin sector is genuinely periodic for a double
primitive lattice translation, independently of the frequency. -/
theorem spinHalfPlaneWave_x_two_periodic
    (ε δ : Bool) (m n : ℤ) (x y : ℝ) :
    spinHalfPlaneWave ε δ m n (x+2) y =
      spinHalfPlaneWave ε δ m n x y := by
  calc
    spinHalfPlaneWave ε δ m n (x+2) y =
        spinHalfPlaneWave ε δ m n ((x+1)+1) y := by ring
    _ = halfSpinHolonomy ε *
        spinHalfPlaneWave ε δ m n (x+1) y :=
      spinHalfPlaneWave_x_holonomy ε δ m n (x+1) y
    _ = halfSpinHolonomy ε ^ 2 *
        spinHalfPlaneWave ε δ m n x y := by
      rw [spinHalfPlaneWave_x_holonomy]
      ring
    _ = _ := by rw [halfSpinHolonomy_sq, one_mul]

theorem spinHalfPlaneWave_y_two_periodic
    (ε δ : Bool) (m n : ℤ) (x y : ℝ) :
    spinHalfPlaneWave ε δ m n x (y+2) =
      spinHalfPlaneWave ε δ m n x y := by
  calc
    spinHalfPlaneWave ε δ m n x (y+2) =
        spinHalfPlaneWave ε δ m n x ((y+1)+1) := by ring
    _ = halfSpinHolonomy δ *
        spinHalfPlaneWave ε δ m n x (y+1) :=
      spinHalfPlaneWave_y_holonomy ε δ m n x (y+1)
    _ = halfSpinHolonomy δ ^ 2 *
        spinHalfPlaneWave ε δ m n x y := by
      rw [spinHalfPlaneWave_y_holonomy]
      ring
    _ = _ := by rw [halfSpinHolonomy_sq, one_mul]


/-- For an arbitrary integer number of turns around the first
primitive period, the true plane wave acquires the exact integer
power of its spin character, including negative turns. -/
theorem spinHalfPlaneWave_x_integer_holonomy
    (ε δ : Bool) (m n : ℤ) (x y : ℝ) (k : ℤ) :
    spinHalfPlaneWave ε δ m n (x + k) y =
      (halfSpinHolonomy ε) ^ k *
        spinHalfPlaneWave ε δ m n x y := by
  unfold spinHalfPlaneWave
  have he :
      flatPlaneWave (spinHalfFrequencyX ε m)
          (spinHalfFrequencyY δ n) (x + k) y =
        flatPlaneWave (spinHalfFrequencyX ε m)
          (spinHalfFrequencyY δ n) x y *
          Complex.exp (k * flatFrequency (spinHalfFrequencyX ε m)) := by
    unfold flatPlaneWave flatFrequency
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [he, Complex.exp_int_mul,
    spinHalfFrequency_exp_character ε m]
  ring

/-- Same integer-character law along the second generator. -/
theorem spinHalfPlaneWave_y_integer_holonomy
    (ε δ : Bool) (m n : ℤ) (x y : ℝ) (k : ℤ) :
    spinHalfPlaneWave ε δ m n x (y + k) =
      (halfSpinHolonomy δ) ^ k *
        spinHalfPlaneWave ε δ m n x y := by
  unfold spinHalfPlaneWave
  have he :
      flatPlaneWave (spinHalfFrequencyX ε m)
          (spinHalfFrequencyY δ n) x (y + k) =
        flatPlaneWave (spinHalfFrequencyX ε m)
          (spinHalfFrequencyY δ n) x y *
          Complex.exp (k * flatFrequency (spinHalfFrequencyY δ n)) := by
    unfold flatPlaneWave flatFrequency
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [he, Complex.exp_int_mul,
    spinHalfFrequencyY_exp_character δ n]
  ring

/-- The original plane-wave character around ANY actual integer
lattice path is the PRODUCT of the two fundamental holonomies. -/
theorem spinHalfPlaneWave_lattice_holonomy
    (ε δ : Bool) (m n : ℤ) (x y : ℝ) (k l : ℤ) :
    spinHalfPlaneWave ε δ m n (x + k) (y + l) =
      (halfSpinHolonomy ε) ^ k *
        (halfSpinHolonomy δ) ^ l *
        spinHalfPlaneWave ε δ m n x y := by
  rw [spinHalfPlaneWave_x_integer_holonomy,
      spinHalfPlaneWave_y_integer_holonomy]
  ring

end ArithCoh.Jorgenson.ForwardFlatTorus
