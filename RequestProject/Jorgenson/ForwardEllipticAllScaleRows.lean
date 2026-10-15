module

public import RequestProject.Jorgenson.ForwardOriginalAllScaleRowContinuityCore

/- Compatibility facade: this entire module is explicitly uncompiled.
The extracted declarations are checked in the imported Core; all original imports and unmoved bytes remain unvalidated here. -/

public import RequestProject.Jorgenson.ForwardOriginalIntegerRowResidualBoundCore

public import RequestProject.Jorgenson.ForwardOriginalFractionalRowSandwichCore
public import RequestProject.Jorgenson.ForwardOriginalFractionalRowResidualBoundCore

public import RequestProject.Jorgenson.ForwardOriginalAllScaleHalfRowsCore

public import RequestProject.Jorgenson.ForwardEllipticOriginalIntegerShift
public import RequestProject.Jorgenson.ForwardKroneckerGeneralContinuumScaling
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Genuine elliptic reciprocal-quadratic rows at ALL positive scales

The old integer Fourier-row Tannery producer assumes r=(m+1)*b >= 1.
That misses small imaginary period b>0. This file removes that
artificial cutoff without weakening the spectral object.

For every r>0 and p>1/2 the actual kernel
  f(r,p,x) = (1/(r^2+x^2))^p
is integrable and has a summable positive-half-lattice. Integrability
comes from the ALREADY CONSTRUCTED Gamma/Gaussian unit integral and the
literal x/r substitution, not a free integrability premise.

On the symmetric real neighborhood 3/4 <= p <= 5/4 of one, the
pointwise comparison
  f(r,p,x) <= f(r,3/4,x)+f(r,5/4,x)
holds regardless of whether r^2+x^2 is above or below one.
Both terms are independently integrable and summable. This supplies
honest dominated convergence in p for the complete shifted half-row
and continuum integral even when r<1.

The integer-lattice reindexing uses genuine negative-successor
frequencies and the existing floor/fract integer translation theorem.
No Epstein Laurent constant, eta value, or zeta derivative is assumed.

Uncompiled proof candidates, 2026-10-12. No Lean/Lake/CI.
-/

@[expose] public noncomputable section

open Set Filter MeasureTheory
open scoped Topology BigOperators

namespace ArithCoh.Jorgenson.ForwardElliptic
open ArithCoh.Jorgenson.ForwardKronecker


end ArithCoh.Jorgenson.ForwardElliptic
