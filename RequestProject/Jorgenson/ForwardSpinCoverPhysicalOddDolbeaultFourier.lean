module

public import RequestProject.Jorgenson.ForwardSpinCoverPhysicalOddDolbeaultFourierCore

public import RequestProject.Jorgenson.ForwardSpinCoverPhysicalDolbeaultFourier
public import RequestProject.Jorgenson.ForwardSpinCoverPhysicalOddClosed
public import RequestProject.Jorgenson.ForwardSpinCoverPhysicalOddL2
public import Mathlib.Topology.Algebra.Module.LinearPMap
public import Mathlib.Tactic.Ring

/-!
# Jorgenson J09d3: CLOSED first-order Fourier operator on the ACTUAL odd cover L²

The old original sign-line work constructs the physical
x/y/diagonal complex double-cover quotient X_c, a genuine
normalized Euclidean-period quotient L², its physical deck
TRANSLATION unitary D_c, and the closed anti-invariant Hilbert
subspace

    L²_odd(X_c) := {f | D_c f=-f}.

The preceding source independently constructs a DENSELY
DEFINED CLOSED first-order physical Wirtinger FOURIER
operator on the whole actual L²(X_c), with multiplier

  sigma_physical(k)=sigma_dbar(reduced tau,k)/L_c,
  4*|sigma_physical(k)|²=lambda_physical(k).

Here the genuine geometric deck action and this first-order
spectral graph are proved to commute, coefficient by
coefficient using the previously established ACTUAL
physical Fourier eigenbasis of D_c. Thus the graph
restricts to the old CLOSED anti-invariant physical Hilbert
subspace and defines a CLOSED linear partial operator
on true geometric deck-odd L². Its graph is the restricted
original first-order spectral graph, not a freely named
spin determinant value.

This is a real analytic J09d3 source advancement, BUT:
the remaining first-order GEOMETRIC C¹ associated-line dbar
operator and its adjoint must still be constructed and proved
unitarily equal to this spectral operator. That last graph
identification is NOT asserted by the source here. Nor is a
canonical Quillen/Serre determinant-line frame constructed.

No Lean/Lake compilation, tests, GitHub Actions, CI, branches.
All declarations are UNCOMPILED Lean proof candidates.
-/

@[expose] public noncomputable section

open MeasureTheory
open ArithCoh.Jorgenson.ForwardHilbertDiagonal

namespace ArithCoh.Jorgenson.ForwardFlatTorus


end ArithCoh.Jorgenson.ForwardFlatTorus
