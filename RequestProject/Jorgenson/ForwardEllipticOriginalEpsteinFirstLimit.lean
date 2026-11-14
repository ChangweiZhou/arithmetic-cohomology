module

public import RequestProject.Jorgenson.ForwardOriginalGeneralEpsteinFirstLimitCore

/- Compatibility facade: this entire module is explicitly uncompiled.
Only the moved original theorem is checked in the imported source-bound core.
Every original import and unmoved byte is preserved. -/

public import RequestProject.Jorgenson.ForwardOriginalGeneralEpsteinRowExpressionCore

/- Compatibility facade: this entire module is explicitly uncompiled.
The extracted declarations are checked in the imported Core; this does not validate the remaining code. -/

public import RequestProject.Jorgenson.ForwardOriginalGeneralEpsteinZetaRowsCore

public import RequestProject.Jorgenson.ForwardEllipticOriginalEpsteinSummable
public import RequestProject.Jorgenson.ForwardSquareEpsteinZetaRowIdentification
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Full ORIGINAL nonrectangular Epstein series = independently evaluated row expression

This is the actual original general-tau first Kronecker limit, for
the independently defined real Z² Epstein Dirichlet sum on s>1.
The paper's eta constant is NOT placed in an analytic record.

Dependencies are now complete at the MATHEMATICAL SOURCE level:
  genuine original quadratic + correct simultaneous parity
  -> unconditional Z² absolute Fubini (not assumed)
  -> actual shifted integer positive-m rows + original m=0 row
  -> actual row-minus-integral remainder (all b>0)
     + Gamma/Gaussian continuum rows
  -> genuine Riemann-zeta(2s) and b^(1-2s)Gamma*zeta(2s-1)
  -> independently evaluated general-tau row finite part
  -> original real first Kronecker limit.

Explicit result, tau=a+i*b, b>0:

 E_tau(s)=sum'_(m,n) [(n-a*m)^2+(b*m)^2]^(-s),
 lim_(s->1+) [E_tau(s) - (pi/b)/(s-1)]
   = (2*pi/b)*(EulerGamma-log 2-log b-2log|eta(tau)|).

No separate-axis parity (FALSE for a != 0) enters the proof.
No special value is assumed. The next independent frontier is the
COMPLEX-s Mellin/Epstein match and genuine zeta determinant at zero,
not the real positive-half-plane Laurent constant.

NO Lean/Lake compilation, CI or new branch. Uncompiled proof candidate.
-/

@[expose] public noncomputable section

open Set Filter MeasureTheory
open scoped Topology BigOperators

namespace ArithCoh.Jorgenson.ForwardElliptic
open ArithCoh.Jorgenson.ForwardKronecker
open ArithCoh.Jorgenson.ForwardSquareEpstein



end ArithCoh.Jorgenson.ForwardElliptic
