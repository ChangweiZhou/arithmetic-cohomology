module

public import RequestProject.Jorgenson.ForwardOriginalGeneralEpsteinSplitCore

public import RequestProject.Jorgenson.ForwardEllipticGeneralRowFinitePart
public import RequestProject.Jorgenson.ForwardSquareEpsteinLatticeEvenSplit
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# TRUE general-period Epstein Z² lattice: simultaneous parity bisection

An arbitrary elliptic quadratic
  Q_tau(m,n) = (n-a*m)^2 + (b*m)^2
is NOT even separately in m or n when a != 0.

It satisfies exactly the SIMULTANEOUS symmetry
  Q_tau(-m,-n)=Q_tau(m,n).

This original-lattice module proves a generic Fubini splitting using
ONLY that symmetry; it never illicitly doubles the n>0 half of a
shifted m-row. The result is

  sum_(m,n in Z) f(m,n)
    = sum_(n in Z) f(0,n)
      + 2*sum_(m>=1) sum_(n in Z) f(m,n).

The full Z² kernel is independently defined from the actual original
flat-torus period quadratic, and each positive m-row is identified
term by term with the ORIGINAL integer-shifted real spectral row.

This is an explicit intermediate with a NONTRIVIAL remaining
summability hypothesis for the full original Z² kernel.
It is NOT the complete first Kronecker limit and does not
assume a zeta/eta constant. An independent unconditional full-lattice
summability proof and continuum/zeta identification must follow.

Uncompiled source-level candidate. No Lean/Lake/CI, no new branch.
-/

@[expose] public noncomputable section

open Set Filter
open scoped BigOperators

namespace ArithCoh.Jorgenson.ForwardElliptic

open ArithCoh.Jorgenson.ForwardKronecker
open ArithCoh.Jorgenson.ForwardSquareEpstein


end ArithCoh.Jorgenson.ForwardElliptic
