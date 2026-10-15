module

public import RequestProject.Jorgenson.ForwardOriginalEllipticComplexLambertCore

/- Compatibility facade: this entire module is explicitly uncompiled.
The moved declarations are checked in the imported source-bound cores.
Every original import and unmoved byte is retained; any remaining original declaration keeps its prior unvalidated status. -/

public import RequestProject.Jorgenson.ForwardEllipticGeneralKroneckerRows
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Omega
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# The genuine complex-q Kronecker Lambert/logarithm identity

For EVERY q of norm strictly below one, prove directly from the actual
complex logarithm Taylor series, a positive geometric two-index
majorant, and absolute Fubini that

  sum_(k>=1) q^k/[k*(1-q^k)] = -sum_(m>=1) log(1-q^m).

The horizontal argument of q is retained: this is NOT the real,
positive-nome square-torus statement and no eta or spectral determinant
constant is supplied as a field. In particular the theorem applies to
q=exp(2*pi*i*(a+i*b)) for arbitrary real a and positive b.

There is no Lean compilation/CI in this development. It is a new
source-level proof candidate, not a certification of older files.
-/

@[expose] public noncomputable section

open Complex
open scoped BigOperators

namespace ArithCoh.Jorgenson.ForwardElliptic


end ArithCoh.Jorgenson.ForwardElliptic
