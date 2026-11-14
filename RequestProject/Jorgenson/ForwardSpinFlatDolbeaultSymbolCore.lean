module

public import RequestProject.Jorgenson.ForwardFlatTorusFourierModes
public import RequestProject.Jorgenson.ForwardFlatTorusSpinHalfSpectrum
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-! Original scalar coefficient Wirtinger symbol. Exact-name/body extraction.
The factor four concerns scalar coefficients in the Euclidean trivialization.
It does not identify the metric on the actual (0,1)-form target or a canonical Quillen operator. -/

@[expose] public noncomputable section
namespace ArithCoh.Jorgenson.ForwardFlatTorus

/-- Literal original complex-coordinate Wirtinger derivative
on the real coordinate covering plane of C/(Z+tau Z). -/
def originalFlatDolbeaultPlane
    (a b : ℝ) (f : ℝ → ℝ → ℂ) (x y : ℝ) : ℂ :=
  (1/2 : ℂ) *
    ((1-Complex.I*((a/b : ℝ) : ℂ)) *
        deriv (fun r : ℝ => f r y) x +
      (Complex.I/((b:ℝ):ℂ)) *
        deriv (fun r : ℝ => f x r) y)

/-- The ORIGINAL dbar Fourier symbol, independently of any
scalar/eta spectral determinant. -/
def originalFlatDolbeaultSymbol
    (a b u v : ℝ) : ℂ :=
  (((Real.pi/b : ℝ) : ℂ)) *
    ((((a*u-v : ℝ) : ℂ)) +
      Complex.I*((b*u : ℝ) : ℂ))

/-- Differentiate an ACTUAL complex exponential Fourier wave
using its previously constructed REAL partial derivatives.
The result is precisely the original Wirtinger symbol. -/
theorem originalFlatDolbeaultPlane_wave
    (a b u v x y : ℝ) (hb : b ≠ 0) :
    originalFlatDolbeaultPlane a b
      (flatPlaneWave u v) x y =
    originalFlatDolbeaultSymbol a b u v *
      flatPlaneWave u v x y := by
  unfold originalFlatDolbeaultPlane
  rw [flatPlaneWave_deriv_x,flatPlaneWave_deriv_y]
  unfold originalFlatDolbeaultSymbol flatFrequency
  push_cast
  field_simp [hb,Real.pi_ne_zero] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

/-- The ORIGINAL spin/Floquet plane wave has exactly the same
first-order Wirtinger differentiation rule, with real
half-characteristic frequencies coming from the true spin
holonomies of the original two primitive periods. -/
theorem originalSpinHalfDolbeaultPlane_wave
    (a b : ℝ) (hb : b ≠ 0)
    (ε δ : Bool) (m n : ℤ) (x y : ℝ) :
    originalFlatDolbeaultPlane a b
      (spinHalfPlaneWave ε δ m n) x y =
      originalFlatDolbeaultSymbol a b
        (spinHalfFrequencyX ε m)
        (spinHalfFrequencyY δ n) *
      spinHalfPlaneWave ε δ m n x y := by
  exact originalFlatDolbeaultPlane_wave a b
    (spinHalfFrequencyX ε m)
    (spinHalfFrequencyY δ n) x y hb

/-- Exact real part of the original Wirtinger/Floquet symbol. -/
theorem originalFlatDolbeaultSymbol_re
    (a b u v : ℝ) (hb : b ≠ 0) :
    (originalFlatDolbeaultSymbol a b u v).re =
      Real.pi/b*(a*u-v) := by
  unfold originalFlatDolbeaultSymbol
  simp [Complex.mul_re,Complex.add_re,Complex.I_re,Complex.I_im]

/-- Exact imaginary part: the horizontal original Fourier
frequency contributes pi*u, with no extra b or 2pi factor. -/
theorem originalFlatDolbeaultSymbol_im
    (a b u v : ℝ) (hb : b ≠ 0) :
    (originalFlatDolbeaultSymbol a b u v).im =
      Real.pi*u := by
  unfold originalFlatDolbeaultSymbol
  simp [Complex.mul_im,Complex.add_im,Complex.I_re,Complex.I_im]
  field_simp [hb]

/-- The original SCALAR differential Laplacian eigenvalue is
FOUR times the complex Hermitian squared norm of the genuine
dbar Fourier symbol, for every real frequency and b!=0. -/
theorem originalScalarEigenvalue_eq_four_dolbeaultNormSq
    (a b u v : ℝ) (hb : b ≠ 0) :
    flatTorusEigenvalue a b u v =
      4*Complex.normSq (originalFlatDolbeaultSymbol a b u v) := by
  rw [Complex.normSq_apply,
    originalFlatDolbeaultSymbol_re a b u v hb,
    originalFlatDolbeaultSymbol_im a b u v hb]
  unfold flatTorusEigenvalue
  field_simp [hb]
  ring

/-- The SAME original factor FOUR holds for ALL three
nontrivial half-spin characters and each of their literal
signed integer Fourier frequencies. This source step is
necessary for a closed dbar-adjoint/Quillen comparison. -/
theorem originalSpinEigenvalue_eq_four_dolbeaultNormSq
    (a b : ℝ) (hb : b ≠ 0)
    (ε δ : Bool) (m n : ℤ) :
    spinHalfEigenvalue a b ε δ m n =
      4*Complex.normSq
        (originalFlatDolbeaultSymbol a b
          (spinHalfFrequencyX ε m)
          (spinHalfFrequencyY δ n)) :=
  originalScalarEigenvalue_eq_four_dolbeaultNormSq
    a b (spinHalfFrequencyX ε m)
    (spinHalfFrequencyY δ n) hb

end ArithCoh.Jorgenson.ForwardFlatTorus
