module

public import RequestProject.Jorgenson.ForwardOriginalIntegerRowTanneryCore

/- Compatibility facade: this entire module is explicitly uncompiled.
The extracted declarations are checked in the imported Core; all original imports and unmoved bytes remain unvalidated here. -/

public import RequestProject.Jorgenson.ForwardEllipticAllScaleRows
public import RequestProject.Jorgenson.ForwardKroneckerRowSeriesDomination
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Original elliptic Epstein integer-row Tannery for EVERY Im tau > 0

The previous source reached the genuine Z-index Fourier row only under
b >= 1. This file removes that restriction.

For tau=a+i*b with b>0, write M=m+1>=1 and r=M*b. At
3/4 <= p <= 5/4 the *actual* shifted row residual satisfies

  |sum_(n:Z) [(n-M*a)^2+(M*b)^2]^(-p)
      - integral_R [(x)^2+(M*b)^2]^(-p) dx|
    <= 2 * (1/(M*b)^2)^p
    <= C_b/M^(3/2),

  C_b = 2*(1+(1/b^2)^(5/4)).

The bound follows from the ALL-SCALE real shift estimate, with the
two exponent comparisons done separately for the integer index M
and for the fixed period b. It holds for arbitrarily small b>0:
no silent assumption M*b>=1 is used.

Actual single-row continuity at p=1 is inherited from the TWO-
EXPONENT dominated-convergence proof. A genuine summable p-series
majorant then gives an all-b Tannery theorem about the ORIGINAL
integer Fourier Epstein remainder, for every real horizontal a.

This closes the missing all-Im-tau row convergence cut as an
UNCOMPILED source-level candidate, not a certified proof.
It does NOT yet identify the original exponent-1 integer rows with
the existing complex cotangent row nor finish the entire Epstein
Laurent constant. No Lean/Lake/CI run.
-/

@[expose] public noncomputable section

open Set Filter MeasureTheory
open scoped Topology BigOperators

namespace ArithCoh.Jorgenson.ForwardElliptic

open ArithCoh.Jorgenson.ForwardKronecker


end ArithCoh.Jorgenson.ForwardElliptic
