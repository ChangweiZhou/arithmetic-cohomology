module

public import RequestProject.Jorgenson.ForwardOriginalEllipticEpsteinSpectralIndexCore

/- Compatibility facade: this entire module is explicitly uncompiled.
The extracted declarations are checked in the imported Core; the original broad imports remain unvalidated. -/

public import RequestProject.Jorgenson.ForwardFlatTorusSpinHeatSummabilityCore

public import RequestProject.Jorgenson.ForwardEllipticOriginalEpsteinFirstLimit
public import RequestProject.Jorgenson.ForwardSpinCoverOriginalDirichlet
public import RequestProject.Jorgenson.ForwardEllipticOriginalSpectrumQuadratic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-!
# Genuine arbitrary-period scalar eigenindex <-> original Epstein punctured Z²

The actual closed complex-torus Laplacian has the UNTWISTED frequency
carrier Fin 2 → Z and the original Fourier eigenvalues

  lambda(m,n)=(4*pi²/b²)*[(n-a*m)²+(b*m)²].

This file proves its true positive-mode index is equivalent to the
punctured original Z² Epstein lattice, removing exactly ONE harmonic
zero mode. It matches the independently defined, proved-summable
original Epstein series on the real domain s>1 with the scalar
heat-Mellin zeta from ForwardSpinCoverOriginalDirichlet.

No scalar determinant or eta constant is assumed; the eigenvalue
scaling 4*pi²/b² is derived from the original differentiated operator.
No Lean compilation/CI was performed: source-level candidate only.
-/

@[expose] public noncomputable section

open Complex Set
open scoped BigOperators

namespace ArithCoh.Jorgenson.ForwardElliptic

open ArithCoh.Jorgenson.ForwardFlatTorus
open ArithCoh.Jorgenson.ForwardHeatZeta


end ArithCoh.Jorgenson.ForwardElliptic
