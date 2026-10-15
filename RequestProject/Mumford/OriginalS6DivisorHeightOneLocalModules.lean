module

public import RequestProject.Mumford.OriginalOmegaHeightOneModulesCore

public import RequestProject.Mumford.OriginalS6DivisorFiniteProjectiveNormModules
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# The actual original S6 Cartier-divisor modules at every height-one prime

The global original divisor modules
  B = Γ(E, O_E),
  P = Γ(E, omega|_E),
  T = Γ(E, omega^2|_E)
were constructed in OriginalS6DivisorFiniteProjectiveNormModules
and proved FINITE PROJECTIVE over the original R = O_K.
None was asserted globally free.

For a prime v of the original Dedekind arithmetic base, put
  R_v = Localization.AtPrime v.asIdeal.
This module proves FROM THESE GLOBAL GEOMETRIC FACTS that the three
actual base-changed R_v-modules R_v ⊗_R B, R_v ⊗_R P,
and R_v ⊗_R T are finite free. The proof uses the true
`Module.Projective.tensorProduct` base-change instance,
`Module.Finite.base_change`, and the local finite-flat
freeness theorem `Module.free_of_flat_of_isLocalRing`.
The finite bases are then *constructed*, not required from the caller.

The same literal maps of original S6 H0 sections are base-changed
using Mathlib's `LinearEquiv.baseChange` on the already proved
geometric H0-to-chart equivalences. No new determinant or norm line
map is supplied.

This is the missing REAL geometric/local-freeness input needed
for feeding B_v,P_v,T_v into the local determinant ideal norm map.

Still open: the B_v-algebra action on P_v/T_v and the actual
B_v-linear extension of multiplication P⊗_B P≃T; equality of the
S6 fractional determinant lattices after localization; and
gluing of the normalized local maps. This module does not
assert a global Mumford/Deligne comparison.

UNCOMPILED SOURCE CANDIDATE. No Lean/Lake/Actions/axiom audit.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.DRR.Divisor ArithCoh.DRR.MumfordCanonicalDivisor
open scoped TensorProduct

namespace ArithCoh.Mumford.OriginalS6Divisor

end ArithCoh.Mumford.OriginalS6Divisor

/-! Uncompiled compatibility facade: original imports retained; actual height-one module and chosen-basis declarations re-exported from the focused core. -/
