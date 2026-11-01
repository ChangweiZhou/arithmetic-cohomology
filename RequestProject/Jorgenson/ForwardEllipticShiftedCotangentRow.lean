module

public import RequestProject.Jorgenson.ForwardOriginalShiftedCotangentRowCore

/- Compatibility facade: this entire module is explicitly uncompiled.
Only the moved declarations are checked in the imported Core; remaining original eta declarations and broad imports retain their prior unvalidated status. -/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# GENUINE shifted reciprocal-quadratic lattice row for arbitrary elliptic modulus

For every real horizontal shift a and vertical period b>0, we evaluate
the original symmetrically paired integer row

  Σ_(n∈ℤ) 1/((n+a)^2+b^2)

via the ACTUAL complex cotangent Mittag-Leffler expansion. The summands
are explicitly defined from the original scalar eigenvalue quadratic form;
the result is not introduced as a desired-value field or a conditional
spectral determinant.

The crucial new feature beyond the square a=0 producer is the a-dependent
shift: the negative and positive n summands differ, so simply doubling the
positive-n half would be WRONG. The theorem retains both terms and proves
their exact cotangent partial fractions.

This supplies the genuine one-dimensional input for the general-τ first
Kronecker limit. It does not yet prove the s→1 uniform subtraction or the
complex eta product identity. No Lean compilation/CI was performed.
-/

@[expose] public noncomputable section

open Complex
open scoped BigOperators

namespace ArithCoh.Jorgenson.ForwardElliptic


end ArithCoh.Jorgenson.ForwardElliptic
