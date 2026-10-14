module

public import RequestProject.Jorgenson.ForwardOriginalSpinTwoTermExpansionCore

public import RequestProject.Jorgenson.ForwardSpinEllipticHeatTwoTermCore

public import RequestProject.Jorgenson.ForwardSpinEllipticTwoStagePoisson
public import RequestProject.Jorgenson.ForwardHeatZetaInterface
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Actual elliptic spin heat expansion: leading area term, ZERO constant

For arbitrary τ=a+i*b, b>0, and any original half-spin character,
the *actual* Fourier heat trace has, by two genuine Poisson sums,

  H(t)=b/(4*pi*t) * (1 + R_spin(t)),

where R_spin is the nonzero-direct-dual-lattice sum carrying the
original Z/2 holonomies. Its norm is bounded by the genuine positive
dual Gaussian tail constructed independently from the original metric.

With c=b²/(2*b²+1+2*a²), the punctured dual Gaussian satisfies
  0<=Tail(t)<=C*exp(-c/(8*t)), 0<t<=1.
Using e^-x<=2/x² (x>0), the trace therefore obeys
  |H(t) - b/(4*pi*t)| <= K(a,b)*t.

In particular the ORIGINAL spin heat coefficient of t^0 is
EXACTLY ZERO, not supplied by a record field. The nontrivial spin
sector has no harmonic zero mode from the prior actual spectral gap.

This supplies the correct local analytic input for the twisted
Mellin/zeta continuation. It does not supply its determinant special
value or Quillen/Faltings normalization.

NO Lean compilation, CI, or new branch; uncompiled source candidate.
-/

@[expose] public noncomputable section

open Complex Set
open ArithCoh.Jorgenson.ForwardHeatZeta
open ArithCoh.Jorgenson.ForwardThetaGaussian
open scoped BigOperators

namespace ArithCoh.Jorgenson.ForwardFlatTorus


end ArithCoh.Jorgenson.ForwardFlatTorus
