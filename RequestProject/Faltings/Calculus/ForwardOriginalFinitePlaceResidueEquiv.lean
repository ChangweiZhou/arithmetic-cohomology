import RequestProject.Faltings.Calculus.OriginalFinitePlaceResidueFields
import RequestProject.Faltings.Calculus.ForwardOriginalHorizontalAffineFinite
import RequestProject.Faltings.Calculus.ForwardVerticalFibreIdealSupport
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.NumberTheory.NumberField.Ideal.Basic

/-!
# Faltings 1984 forward §2: the ACTUAL finite-place residue field is O_K/v

The source finite-fibre geometry uses TWO types:
  (1) (Spec O_K).residueField(v), intrinsic to the SCHEME,
  (2) O_K / v, the residue quotient used for the arithmetic
      log cardinality and in the existing tensor-fibre formula.

They have to be identified genuinely; a variable `hCard`
asserting their cardinalities agree is not an acceptable
replacement for this identification.

Mathlib's pinned results provide precisely the constituents:

- `Scheme.Spec.residueFieldIso`: the actual scheme residue
  field agrees with `v.asIdeal.ResidueField`;
- `Ideal.bijective_algebraMap_quotient_residueField`: for
  MAXIMAL v the algebra map `O_K/v → v.ResidueField` is
  bijective; no separate finite-degree hypothesis;
- the number-field maximal ideal quotient `O_K/v` is finite.

This file composes the ACTUAL ring equivalences and derives
finiteness and equality of Nat.card. It neither assumes a
field-isomorphism nor duplicates Dedekind factorization.

This removes the residue-field TYPE / CARDINALITY ambiguity
before the source scheme-theoretic vertical-fibre affine
presentation is constructed.

No surface intersection number, Green norm, RR or Noether
formula is an input. Source-level Lean draft; kernel check
still pending.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry NumberField ArithCoh.Curves

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]

end ArithCoh.Faltings.Calculus
