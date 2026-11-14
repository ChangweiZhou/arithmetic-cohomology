module

public import RequestProject.Jorgenson.ForwardOriginalEllipticSignedNomeRowsCore

/- Compatibility facade: this entire module is explicitly uncompiled.
The moved declarations are checked in the imported source-bound cores.
Every original import and unmoved byte is retained; any remaining original declaration keeps its prior unvalidated status. -/

public import RequestProject.Jorgenson.ForwardEllipticPeriodCore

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


end ArithCoh.Jorgenson.ForwardElliptic
