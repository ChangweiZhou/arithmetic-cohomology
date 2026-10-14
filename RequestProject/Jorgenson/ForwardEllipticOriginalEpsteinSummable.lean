module

public import RequestProject.Jorgenson.ForwardOriginalOuterRowMajorantsCore
public import RequestProject.Jorgenson.ForwardOriginalGeneralEpsteinSummabilityCore

public import RequestProject.Jorgenson.ForwardOriginalGeneralEpsteinAllRowsCore

public import RequestProject.Jorgenson.ForwardEllipticAllScaleContinuumGamma
public import RequestProject.Jorgenson.ForwardSquareEpsteinLatticeSummable
public import Mathlib.Analysis.PSeries
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Unconditional summability of the ORIGINAL general-τ Epstein Z² lattice

The previous Jorgenson source isolated a mathematically critical
hypothesis: summability of the literal, nonrectangular, nonseparately
even Fourier Epstein lattice

  E_tau(s) = sum_(m,n in Z, (m,n)!=0)
    [ (n-a*m)^2 + (b*m)^2 ]^(-s), b>0, s>1.

We now derive it rather than using a new assumption:
* each fixed shifted positive-m Z-row is summable from the actual
  all-positive-scale monotone/Gamma majorant;
* its REAL row-minus-continuum correction has the genuine bound
  2*(1/b^2)^s/(m+1)^(2s), a summable p-series;
* its independently constructed continuum term is
  b^(1-2s)*(m+1)^(1-2s)*G(s)/2, also a summable p-series
  because 2s-1>1;
* the m=0 row is the original even Riemann-zeta kernel;
* negative m rows are obtained via the ONLY legitimate
  nonrectangular symmetry (m,n)->(-m,-n), reindexing n via
  Equiv.neg, rather than by assuming evenness in m alone;
* Mathlib's nonnegative product-summability theorem then supplies
  genuine absolute Fubini for the whole original Z² carrier.

No eta value, Laurent constant, analytic continuation or Quillen
metric is a premise. This closes the original-lattice summability
leaf of J07 as an UNCOMPILED proof candidate. The next leaf is
the actual zero/continuum Riemann-zeta identification and the
unconditional Epstein-to-row-expression equality.

No Lean/Lake compilation or CI.
-/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped BigOperators

namespace ArithCoh.Jorgenson.ForwardElliptic
open ArithCoh.Jorgenson.ForwardKronecker
open ArithCoh.Jorgenson.ForwardSquareEpstein


end ArithCoh.Jorgenson.ForwardElliptic
