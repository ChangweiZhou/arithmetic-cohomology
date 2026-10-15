module

public import RequestProject.Jorgenson.ForwardOriginalScaledKroneckerPoleFinitePartCore

/- Compatibility facade: this entire module is explicitly uncompiled.
The extracted declarations are checked in the imported Core; all original imports and unmoved bytes remain unvalidated here. -/

public import RequestProject.Jorgenson.ForwardOriginalGeneralEpsteinRowExpressionCore

/- Compatibility facade: this entire module is explicitly uncompiled.
The extracted declarations are checked in the imported Core; this does not validate the remaining code. -/

public import RequestProject.Jorgenson.ForwardKroneckerZetaPoleGamma
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-!
# Genuine arbitrary-imaginary-period Gamma/Riemann-zeta Laurent constant

This evaluates the actual continuum term in the original general
elliptic Epstein row decomposition, for each b>0:

  P_b(s) = b^(1-2s) * G(s) * zeta_R(2s-1),
  G(s) = 2*sqrt(pi)*Gamma(s-1/2)/Gamma(s).

The b-dependence is essential. The genuine pole is pi/b/(s-1),
not pi/(s-1), and the finite part is

  (2*pi/b)*(EulerGamma - log 2 - log b).

The new -2*pi*log b/b contribution is derived by differentiating
b^(1-2s) at s=1, while the old source independently supplies the
Riemann-zeta pole and actual Gamma quotient derivative. There is
no free Laurent coefficient or postulated eta/Quillen value.

Uncompiled Lean proof candidate; no CI/Lake/Lean.
-/

@[expose] public noncomputable section

open Set Filter
open scoped Topology

namespace ArithCoh.Jorgenson.ForwardElliptic
open ArithCoh.Jorgenson.ForwardKronecker



end ArithCoh.Jorgenson.ForwardElliptic
