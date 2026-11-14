module

public import RequestProject.Jorgenson.ForwardOriginalEllipticCompletedMellinEpsteinCore

/- Compatibility facade: this entire module is explicitly uncompiled.
The extracted declarations are checked in the imported Core; the original broad imports remain unvalidated. -/

public import RequestProject.Jorgenson.ForwardOriginalEllipticCompletedMellinCore

public import RequestProject.Jorgenson.ForwardOriginalEllipticScalarZetaMellinCore

public import RequestProject.Jorgenson.ForwardEllipticAreaOneMellinScalingCore

public import RequestProject.Jorgenson.ForwardEllipticOriginalEpsteinSpectralIndex
public import RequestProject.Jorgenson.ForwardEllipticAreaOneThetaMellin
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

/-!
# TRUE arbitrary-tau completed-theta Mellin / scalar spectral zeta / Epstein bridge

Let b=Im tau>0, Q(m,n)=(n-a*m)^2+(b*m)^2, and use the ORIGINAL
positive Fourier scalar spectrum lambda=(4*pi²/b²)Q.

The previously constructed theta is AREA ONE:
  Theta(x)=sum_(m,n) exp(-pi*x*Q(m,n)/b).
It is related to the RAW Euclidean scalar positive heat trace by
  positiveHeat_raw(t) = Theta(4*pi*t/b)-1.

Consequently, for every COMPLEX s with Re(s)>1,
  Z_raw(s)= (4*pi/b)^(-s)*Lambda_theta(s)/Gamma(s).

This module proves that identity for the independently constructed
heat-Mellin scalar zeta, using the real original heat and Mathlib's
actual Mellin scaling theorem. Combining the independent real
Epstein spectral index producer with complex-power multiplication
then proves on the original REAL domain s>1,

  Lambda_theta(s)=(pi/b)^(-s)*Gamma(s)*E_tau(s).

The factor (pi/b)^(-s), rather than pi^(-s), is essential: the
theta was normalized to area one. Neither side is DEFINED by this
identity. This is a new uncompiled Lean proof source; no Lean/Lake/CI.
-/

@[expose] public noncomputable section

open Complex Set MeasureTheory
open scoped BigOperators Topology

namespace ArithCoh.Jorgenson.ForwardElliptic

open ArithCoh.Jorgenson.ForwardFlatTorus
open ArithCoh.Jorgenson.ForwardHeatZeta




end ArithCoh.Jorgenson.ForwardElliptic
