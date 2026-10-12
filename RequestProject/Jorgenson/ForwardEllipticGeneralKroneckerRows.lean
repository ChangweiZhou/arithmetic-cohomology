module

public import RequestProject.Jorgenson.ForwardEllipticCotangentNome
public import RequestProject.Jorgenson.ForwardEllipticOriginalSpectrumQuadratic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# Original general-τ Kronecker row: true operator frequency and q_tau^m

This file closes an otherwise easy-to-miss bridge:
  the original flat-torus operator gives shift u=-m*a, v=m*b,
  whereas the standard eta nome is q_tau=exp(2*pi*i*(a+i*b)).

Their m-th row nomes are CONJUGATE, not identical:
  q_row(-m*a,m*b) = conj(q_tau^m).
The real-part correction required by the cotangent formula is
unchanged by conjugation. Consequently the ORIGINAL positive-m
spectral row-minus-integral value at s=1 is

  2*pi/(m*b) * Re(q_tau^m/(1-q_tau^m)).

The sign convention in the mode (m,n) thus agrees exactly with the
holomorphic eta product, without replacing tau by -bar(tau) in the
final determinant.

This is original-object arithmetic; neither the Kronecker finite
part nor the target eta determinant is a hypothesis. Uniform
summation in the m parameter and general-zeta continuation remain
separate producers. Uncompiled source; no CI/New branch.
-/

@[expose] public noncomputable section

open Complex

namespace ArithCoh.Jorgenson.ForwardElliptic

def originalEllipticTau (a b : ℝ) : ℂ :=
  (a : ℂ) + (b : ℂ) * Complex.I

def originalEllipticNome (a b : ℝ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
    originalEllipticTau a b)

/-- Exact positivity needed by Mathlib's actual upper-half-plane
Dedekind eta product at the original geometric tau. -/
theorem originalEllipticTau_im (a b : ℝ) :
    (originalEllipticTau a b).im = b := by
  simp [originalEllipticTau, Complex.add_im, Complex.mul_im]

theorem originalEllipticNome_norm_lt_one
    (a b : ℝ) (hb : 0 < b) :
    ‖originalEllipticNome a b‖ < 1 := by
  have hUpper : 0 < (originalEllipticTau a b).im := by
    rw [originalEllipticTau_im]; exact hb
  exact UpperHalfPlane.norm_exp_two_pi_I_lt_one
    ⟨originalEllipticTau a b,hUpper⟩

/-- A change of sign on the REAL part of tau conjugates the
original eta nome (because complex conjugation also reverses i). -/
theorem rowNome_eq_conj_originalNome (a b : ℝ) :
    actualEllipticNome (-a) b =
      Complex.conj (originalEllipticNome a b) := by
  unfold actualEllipticNome originalEllipticNome
    upperShift originalEllipticTau
  rw [← Complex.exp_conj]
  congr 1
  simp [map_mul, Complex.conj_I]
  ring

/-- At each positive integer m the ACTUAL Fourier row shift is
the conjugate of q_tau^m. -/
theorem originalEllipticPositiveMode_nome
    (a b : ℝ) (m : ℕ) :
    actualEllipticNome (-((m : ℝ) * a)) ((m : ℝ) * b) =
      Complex.conj (originalEllipticNome a b ^ m) := by
  have hm := actualEllipticNome_scale_nat (-a) b m
  rw [← hm, rowNome_eq_conj_originalNome a b]
  simp only [map_pow]

/-- The genuine positive Fourier spectral row, with the original
operator shift -m*a and positive transverse period m*b. -/
def originalEllipticPositiveRow (a b : ℝ) (m : ℕ) : ℂ :=
  actualShiftedPairedRow (-((m + 1 : ℕ) : ℝ) * a)
    (((m + 1 : ℕ) : ℝ) * b)

theorem originalEllipticPositiveRow_residual_eq_nome
    (a b : ℝ) (hb : 0 < b) (m : ℕ) :
    originalEllipticPositiveRow a b m -
       (Real.pi : ℂ) / ((((m+1 : ℕ) : ℝ) * b : ℝ) : ℂ) =
      (2 * (Real.pi : ℂ) /
          ((((m+1 : ℕ) : ℝ) * b : ℝ) : ℂ)) *
         (((originalEllipticNome a b ^ (m+1) /
            (1-originalEllipticNome a b ^ (m+1))).re : ℝ) : ℂ) := by
  have hm : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hb' : 0 < ((m + 1 : ℕ) : ℝ) * b := mul_pos hm hb
  have hrow := actualShiftedRow_residual_eq_nome
    (-((m + 1 : ℕ) : ℝ)*a) (((m + 1 : ℕ) : ℝ)*b) hb'
  have hq := originalEllipticPositiveMode_nome a b (m+1)
  unfold originalEllipticPositiveRow
  rw [hrow,hq]
  have hden : originalEllipticNome a b ^ (m+1) ≠ 1 := by
    intro h
    have hqnorm := originalEllipticNome_norm_lt_one a b hb
    have hpow : ‖originalEllipticNome a b ^ (m+1)‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hqnorm (by omega)
    rw [h,norm_one] at hpow
    exact (lt_irrefl (1 : ℝ)) hpow
  have hnum :
    ((Complex.conj (originalEllipticNome a b ^ (m+1)) /
        (1-Complex.conj (originalEllipticNome a b ^ (m+1)))).re : ℝ) =
    (originalEllipticNome a b ^ (m+1) /
        (1-originalEllipticNome a b ^ (m+1))).re := by
    rw [← map_one (starRingEnd ℂ), ← map_sub,
        ← map_div₀, Complex.conj_re]
  rw [hnum]

end ArithCoh.Jorgenson.ForwardElliptic
