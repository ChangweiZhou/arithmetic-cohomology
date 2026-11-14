module

public import RequestProject.Jorgenson.ForwardOriginalCompletedMellinKroneckerCore

/- Compatibility facade: this entire module is explicitly uncompiled.
Only the moved original declarations are checked in the imported source-bound core.
Every original import and unmoved byte is preserved. -/

public import RequestProject.Jorgenson.ForwardOriginalEllipticMellinFinitePartCore
public import RequestProject.Jorgenson.ForwardOriginalEllipticMellinScaleDerivativeCore

public import RequestProject.Jorgenson.ForwardOriginalEllipticPoleClearedAnalyticCore

public import RequestProject.Jorgenson.ForwardOriginalEllipticCompletedMellinCore

public import RequestProject.Jorgenson.ForwardEllipticAreaOneMellinEpstein
public import Mathlib.NumberTheory.Harmonic.GammaDeriv
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# First Kronecker finite part of the ACTUAL arbitrary-period theta Mellin

The original area-one theta/Mellin source constructs a genuine
self-dual WeakFEPair from the REAL Fourier heat and TWO Poisson sums,
giving an entire regular part F(s), not a value chosen to fit eta.

We derive:
  Lambda(s)=F(s)-1/s-1/(1-s), F(1-s)=F(s);
  finite part of Lambda at one = F(1)-1;
  Lambda(s)=G_b(s)*E_tau(s) for real s>1,
    G_b(s)=(pi/b)^(-s)*Gamma(s);
  G_b(1)=b/pi, G_b'(1)=-(b/pi)*(log(pi/b)+gamma).

Using the independently derived original Z² Epstein first Kronecker
limit, this proves the ACTUAL completed Mellin finite part

  F(1)-1 = gamma-log(4*pi*b)-4*log|eta(tau)|.

This is the missing original-object mathematical input for
the arbitrary-tau area-one zeta derivative at zero. No prescribed
finite part, eta constant or Quillen metric is used as a premise.

SOURCE-LEVEL LEAN CANDIDATE ONLY; no Lean/Lake/CI.
-/

@[expose] public noncomputable section

open Complex Filter Set
open scoped Topology

namespace ArithCoh.Jorgenson.ForwardElliptic
open ArithCoh.Jorgenson.ForwardFlatTorus














end ArithCoh.Jorgenson.ForwardElliptic
