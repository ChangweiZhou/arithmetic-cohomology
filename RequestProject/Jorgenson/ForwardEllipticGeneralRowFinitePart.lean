module

public import RequestProject.Jorgenson.ForwardOriginalGeneralRowFinitePartCore

/- Compatibility facade: this entire module is explicitly uncompiled.
Only the moved original theorem is checked in the imported source-bound core.
Every original import and unmoved byte is preserved. -/

public import RequestProject.Jorgenson.ForwardOriginalGeneralEpsteinRowExpressionCore

/- Compatibility facade: this entire module is explicitly uncompiled.
The extracted declarations are checked in the imported Core; this does not validate the remaining code. -/

public import RequestProject.Jorgenson.ForwardEllipticScaledGammaPole
public import RequestProject.Jorgenson.ForwardEllipticOriginalRowEtaLimit
public import RequestProject.Jorgenson.ForwardKroneckerRowExpressionFinitePart
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# General upper-half-plane elliptic Kronecker ROW expression: first finite part

This source combines THREE INDEPENDENT actually constructed
mathematical producers on every tau=a+i*b, b>0:
 (1) the original zero-m Fourier row 2*zeta_R(2s),
 (2) the scaled Gamma/continuum pole
     b^(1-2s)*G(s)*zeta_R(2s-1),
 (3) the original Z-indexed shifted spectral remainder
     2*sum_(m>0) [ sum_(n in Z) f_(mb,s)(n-ma) - integral_R f ].

The first has the genuine zeta(2)=pi^2/6 evaluation;
the second has its TRUE pi/b pole and -log b derivative;
the third has its TRUE nonreal eta limit, including the
constant -pi^2/3 from the eta prefactor.

Adding the three proves, at SOURCE LEVEL, the exact limit
  rowExpression_tau(s) - (pi/b)/(s-1)
   -> (2*pi/b)*(gamma - log 2 - log b - 2*log|eta(tau)|).

The zero row pi^2/3 and eta row -pi^2/3 cancel EXACTLY.
This is still a ROW EXPRESSION, *not yet* an identity to
the independently original Z² Epstein lattice. That
original lattice Fubini/summability/Dirichlet identification
is the next first missing mathematical producer; do not
turn it into a record premise or assert the paper theorem.

No Lean/Lake/CI run. Uncompiled proof candidate, 2026-10-12.
-/

@[expose] public noncomputable section

open Set Filter Complex
open scoped Topology BigOperators

namespace ArithCoh.Jorgenson.ForwardElliptic
open ArithCoh.Jorgenson.ForwardKronecker



end ArithCoh.Jorgenson.ForwardElliptic
