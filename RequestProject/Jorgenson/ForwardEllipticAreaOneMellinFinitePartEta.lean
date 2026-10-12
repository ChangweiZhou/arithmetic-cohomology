module

public import RequestProject.Jorgenson.ForwardEllipticAreaOneMellinFinitePart
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# Genuine area-one completed Mellin eta constant, arbitrary Im tau>0

The previous module proved, from the ORIGINAL Epstein first Kronecker
limit and the ACTUAL Gamma derivative, the value of the finite part of
the independent entire theta Mellin regular part.

Here the b-dependent logarithms are simplified to the convention
needed by the area-one zeta derivative:

  F_b(1)-1 = EulerGamma - log(4*pi) - log(b)
                       - 4*log|DedekindEta(tau)|.

The extra -log(b) is not optional. It is the bridge between area-one
scalar determinant b*|eta|^4 and RAW Euclidean scalar determinant
b^2*|eta|^4. Conflating these would break the Quillen metric scale.

No eta value is defined by the target equation; the proof consumes
the independently constructed Mellin finite-part equality.
No Lean/Lake/CI; UNCOMPILED source only.
-/

@[expose] public noncomputable section

open Complex

namespace ArithCoh.Jorgenson.ForwardElliptic

/-- The actual log of the positive real ratio pi/b has no hidden
complex logarithm branch; both numerator and denominator are positive. -/
theorem originalComplexLogPiOverB (b : ℝ) (hb : 0 < b) :
    Complex.log (((Real.pi/b : ℝ) : ℂ)) =
      ((Real.log Real.pi - Real.log b : ℝ) : ℂ) := by
  rw [← Complex.ofReal_log
    (by positivity : 0 ≤ Real.pi/b),
    Real.log_div Real.pi_ne_zero hb.ne']
  push_cast
  rfl

/-- The actual logarithm log(4*pi) is computed from its positive
real argument. It must not be silently treated as log(4*pi²). -/
theorem originalComplexLogFourPi :
    Complex.log (4*(Real.pi : ℂ)) =
      (((2*Real.log 2 + Real.log Real.pi : ℝ)) : ℂ) := by
  have h : Real.log (4*Real.pi) =
      2*Real.log 2 + Real.log Real.pi := by
    rw [show (4:ℝ)=2^2 by norm_num,
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow]
    ring
  rw [← Complex.ofReal_mul,
    Complex.ofReal_log (by positivity : 0 ≤ 4*Real.pi),h]

/-- MAIN arbitrary-period original area-one completed Mellin
finite part, in exactly the normalization of the TRUE Fourier heat
operator and the original Dedekind eta product. -/
theorem originalAreaOneCompletedFinitePart_eq_eta
    (a b : ℝ) (hb : 0 < b) :
    originalAreaOneCompletedFinitePart a b hb =
      (Real.eulerMascheroniConstant : ℂ) -
        Complex.log (4*(Real.pi : ℂ)) -
        ((Real.log b : ℝ) : ℂ) -
        4*((Real.log
          ‖ModularForm.eta (originalEllipticTau a b)‖ : ℝ) : ℂ) := by
  rw [originalAreaOneCompletedFinitePart_eq_Kronecker a b hb,
    originalEllipticMellinScale_one b,
    originalComplexLogPiOverB b hb,
    originalComplexLogFourPi]
  unfold originalGeneralEpsteinLaurentConstant
  have hP :
      (((Real.pi/b : ℝ) : ℂ)) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  push_cast
  field_simp [hP,hb.ne',Real.pi_ne_zero]
  ring

end ArithCoh.Jorgenson.ForwardElliptic
