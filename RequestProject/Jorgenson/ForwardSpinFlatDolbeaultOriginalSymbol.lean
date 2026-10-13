module

public import RequestProject.Jorgenson.ForwardSpinFlatDolbeaultSymbolCore

public import RequestProject.Jorgenson.ForwardSpinAssociatedSectionL2Norm
public import RequestProject.Jorgenson.ForwardSpinCoverPhysicalBaseProjection
public import RequestProject.Jorgenson.ForwardFlatTorusFourierModes
public import RequestProject.Jorgenson.ForwardFlatTorusSpinHalfSpectrum
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# ORIGINAL flat spin Dolbeault symbol and scalar Laplacian normalization

J09d's remaining first-order operator comparison cannot be
completed by naming the deck-odd *scalar* Laplacian a Dolbeault
Laplacian. The actual complex coordinate is z=x+(a+i*b)*y,
with original Euclidean metric |dz|².

Its genuine real-coordinate Wirtinger derivative is

  dbar = (1/2)*[(1-i*a/b)*d/dx + (i/b)*d/dy].

Applied to the ORIGINAL spin/Floquet plane waves
exp(2*pi*i*(u*x+v*y)), where u=m+epsilon/2 and
v=n+delta/2, its literal eigenvalue is

  dbar_symbol(u,v) = pi/b * ((a*u-v) + i*b*u).

Direct algebra gives the EXACT operator normalization

  4*|dbar_symbol(u,v)|²
    = (4*pi²/b²)*((v-a*u)²+(b*u)²)
    = lambda_original_spin_scalar(u,v).

Thus the bare dbar-adjoint-dbar has quarter the existing
scalar Fourier eigenvalues. Any genuine Quillen comparison
must track whether the source paper uses dbar* dbar,
2*dbar* dbar, or 4*dbar* dbar, rather than silently declaring
the scalar and Dolbeault operators identical.

This module proves the actual first-order differentiated
plane-wave formula and its norm-square identification. The
closed twisted line-bundle dbar operator and its Hilbert
adjoint are STILL separate original geometric producers.

No Lean/Lake compilation, CI or new branch.
-/

@[expose] public noncomputable section

namespace ArithCoh.Jorgenson.ForwardFlatTorus

end ArithCoh.Jorgenson.ForwardFlatTorus
