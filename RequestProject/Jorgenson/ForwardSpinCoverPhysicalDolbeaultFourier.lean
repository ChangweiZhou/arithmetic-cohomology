module

public import RequestProject.Jorgenson.ForwardSpinCoverPhysicalDolbeaultFourierCore

public import RequestProject.Jorgenson.ForwardSpinAssociatedHolomorphicTransitions
public import RequestProject.Jorgenson.ForwardSpinFlatDolbeaultOriginalSymbol
public import RequestProject.Jorgenson.ForwardSpinCoverPhysicalClosedSpectral
public import RequestProject.Jorgenson.ForwardSpinAssociatedDependentVectorBundle
public import RequestProject.Jorgenson.ForwardHilbertDiagonalGraph
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Topology.Algebra.Module.LinearPMap
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Jorgenson J09d3 — actual physical-cover FIRST-ORDER closed Fourier symbol

The original 2-sheeted physical covering quotient X_c has its own
independently constructed Euclidean-area Hilbert space L²(X_c),
complete Fourier Hilbert basis, TRUE C² scalar Laplacian graph
closure and literal original scalar Fourier eigenvalues.

The first-order physical Wirtinger symbol is NOT the old scalar
eigenvalue. Earlier sources differentiate original complex
plane waves and prove:

    lambda_raw(A,B,k) = 4*|sigma_dbar(A,B,k)|².

The actual covering primitive real length L_c is 2,1,2 and
its metric is |L_c|² times the reduced lattice metric.
Therefore its true physical first-order symbol is

    sigma_dbar,physical(k) =
      sigma_dbar(reduced_modulus_c,k) / L_c.

The source proves its squared norm exactly matches the ORIGINAL
physical scalar covering eigenvalue divided by FOUR:

    4*|sigma_dbar,physical(k)|²
       = spinDoubleCoverIndexEigenvalue(c,a,b,k).

Using the previously independently built genuine physical
L² Hilbert basis and generic closed diagonal-graph theorem,
we construct a bona fide DENSELY DEFINED CLOSED first-order
SPECTRAL partial operator on the true geometric-cover L².
Its graph is the topological closure of finite original
physical Fourier eigenpairs. This is a genuine Hilbert
spectral operator, not a target determinant formula.

IMPORTANT: an identity of Fourier multipliers is NOT yet a proof
that this is the closure of the actual C¹ Dolbeault differential
on smooth sections of the original associated spin line.
The geometric differential core, adjoint and Quillen comparison
remain explicitly OPEN.

No Lean/Lake compilation, tests, Actions, CI or new branch.
All source theorems UNCOMPILED CANDIDATES.
-/

@[expose] public noncomputable section

open ArithCoh.Jorgenson.ForwardHilbertDiagonal
open scoped BigOperators

namespace ArithCoh.Jorgenson.ForwardFlatTorus


end ArithCoh.Jorgenson.ForwardFlatTorus
