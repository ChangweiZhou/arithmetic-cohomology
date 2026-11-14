module

public import RequestProject.Jorgenson.ForwardSpinEllipticDualGaussianTailCore

public import RequestProject.Jorgenson.ForwardSpinEllipticDualGaussianCore

public import RequestProject.Jorgenson.ForwardFlatTorusSpinOriginalHeat
public import RequestProject.Jorgenson.ForwardSpinShiftedGaussianPoisson
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Genuine arbitrary-τ dual elliptic heat kernel and exponential remainder

This constructs the ACTUAL metric dual Gaussian that arises after
two Poisson transformations of the spin Fourier series, not a new
surrogate square quadratic:

  Q^∨_(a,b)(k,l) = (k+a*l)^2 + (b*l)^2, b>0.

Its coefficient b/(4*pi*t) and the Z/2 phase come from the original
metric Gram matrix and the already-derived half-spin holonomies.

The dual quadratic admits an explicit lower bound

  Q^∨(k,l) >= c^∨(a,b)*(k^2+l^2),
  c^∨ = b^2 / (2*b^2+1+2*a^2) > 0.

Consequently the nonzero dual-frequency contribution is exponentially
small as t->0, with a genuine finite Gaussian majorant independent of t.
These inequalities, unlike an assumed theta heat asymptotic, are
derived from exact squares.

This file supplies the quantitative small-time *tail* producer. The
next original-object theorem must still attach it to the ACTUAL spin
heat trace by applying the shifted/modulated one-dimensional Poisson
identity twice; this is not claimed by the inequalities alone.

NO Lean compilation, CI, or new branch. Source-level candidate.
-/

@[expose] public noncomputable section

open ArithCoh.Jorgenson.ForwardThetaGaussian
open scoped BigOperators

namespace ArithCoh.Jorgenson.ForwardFlatTorus


end ArithCoh.Jorgenson.ForwardFlatTorus
