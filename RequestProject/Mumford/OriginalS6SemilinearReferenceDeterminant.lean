module

public import RequestProject.Mumford.OriginalS6HeightOneActualDeterminantIdeals
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.RingTheory.Norm.Basic

/-!
# Semilinear determinant-coordinate transport: local Frac(R_v) to original K

The original S6 Q1/Q2 lattice comparison is now an equality of
determinant ideals in the ORIGINAL K-generic vector space.
The locally constructed positive norm has a separate frame in
F_v = FractionRing(R_v).  A field identification e:F_v ~= K
cannot be treated as a K-linear map on the old F_v-module:
it is SEMILINEAR, and its action on determinants is a ring map.

This file proves that mathematical step for an arbitrary real
basis of the same vector space under two field actions.
Let sigma:F ~= K be an actual field ring equivalence and assume
its K-action on V agrees with the original F-action after
coefficient transport.  If b is an F-basis and
b.mapCoeffs sigma h is the induced actual K-basis, then

     (b.mapCoeffs sigma h).det v = sigma (b.det v).

The proof uses the literal coordinate matrices and RingHom.map_det,
not a chosen determinant scalar, rank equality or Picard relation.

Given ANOTHER fixed K-basis c (the one retained in the ORIGINAL S6
IntegralDeterminantData), the normalized scalar is the
repository's existing determinantScalar of the K-linear identity
between b.mapCoeffs and c. We prove it is nonzero, that its
determinant-coordinate equation holds for EVERY tuple, and that
the actual integral determinant ideal changes by exactly its
principal factor. The scalar is not discarded.

The next original-geometry adapter must instantiate V with the
genuine original height-one generic Cartier coefficient space
and sigma with `originalHeightOneLocalFractionAlgEquiv`;
then compare the ratio of the T/P/B scalars with the existing
local positive norm map.

SOURCE-ONLY; no Lean/Lake/Actions or axiom audit.
-/

@[expose] public section
noncomputable section

namespace ArithCoh.Mumford.OriginalS6Divisor

open ArithCoh.DRR ArithCoh.SerreLambda

section SemilinearBasisDeterminant

variable {F K V : Type*}
  [Field F] [Field K]
  [AddCommGroup V] [Module F V] [Module K V]
  {n : ℕ}

/-- A genuine field-ring equivalence identifies the two scalar
actions on the SAME underlying original generic vector space. -/
variable (sigma : F ≃+* K)
  (hAction : ∀ (x : F) (z : V), sigma x • z = x • z)

/-- Exact normalized coordinate comparison of the original F-basis
with its ACTUAL coefficient-transported K-basis. -/
theorem semilinearBasis_repr_apply
    (b : Module.Basis (Fin n) F V) (z : V) (i : Fin n) :
    (b.mapCoeffs sigma hAction).repr z i =
      sigma (b.repr z i) := by
  rfl

/-- For EVERY tuple of original geometric sections, the determinant
under the changed coefficient field is the field-ring-equivalence
image of the old determinant. This is the semilinear piece of the
missing G1.8 local-to-original reference-basis calculation. -/
theorem semilinearBasis_det
    (b : Module.Basis (Fin n) F V) (z : Fin n → V) :
    (b.mapCoeffs sigma hAction).det z =
      sigma (b.det z) := by
  rw [Module.Basis.det_apply, Module.Basis.det_apply]
  have hm :
      (b.mapCoeffs sigma hAction).toMatrix z =
        (b.toMatrix z).map sigma.toRingHom := by
    ext i j
    simp only [Module.Basis.toMatrix_apply,
      Matrix.map_apply, semilinearBasis_repr_apply]
  rw [hm, RingHom.map_det]

/-- The actual normalized scalar measuring the difference
between the semilinearly transported LOCAL basis and the
FIXED original global S6 K-basis is defined from the
existing native determinantScalar, not chosen arbitrarily. -/
noncomputable def semilinearReferenceDeterminantScalar
    (b : Module.Basis (Fin n) F V)
    (c : Module.Basis (Fin n) K V) : K :=
  determinantScalar (b.mapCoeffs sigma hAction) c
    (LinearEquiv.refl K V)

/-- The geometric normalization scalar of the two actual
generic bases is always nonzero; a field change does not
allow introducing a zero reference determinant. -/
theorem semilinearReferenceDeterminantScalar_ne_zero
    (b : Module.Basis (Fin n) F V)
    (c : Module.Basis (Fin n) K V) :
    semilinearReferenceDeterminantScalar sigma hAction b c ≠ 0 :=
  determinantScalar_ne_zero (b.mapCoeffs sigma hAction) c
    (LinearEquiv.refl K V)

/-- Exact determinant coordinate in the ORIGINAL fixed K-basis,
including the nonzero scalar left by transport from the
genuine local F-basis: this is the factor relevant to Q1/Q2. -/
theorem semilinearReferenceDeterminantScalar_det
    (b : Module.Basis (Fin n) F V)
    (c : Module.Basis (Fin n) K V)
    (z : Fin n → V) :
    c.det z =
      semilinearReferenceDeterminantScalar sigma hAction b c *
        sigma (b.det z) := by
  calc
    c.det z =
      determinantScalar (b.mapCoeffs sigma hAction) c
        (LinearEquiv.refl K V) *
          (b.mapCoeffs sigma hAction).det z := by
            simpa only [LinearEquiv.refl_apply] using
              (determinantScalar_mul_det
                (b.mapCoeffs sigma hAction) c
                (LinearEquiv.refl K V) z).symm
    _ = _ := by
      rw [semilinearBasis_det sigma hAction b z]
      rfl

variable {R : Type*}
  [CommRing R] [Algebra R K]
  [Module R V] [IsScalarTower R K V]

/-- The original integral determinant ideal, expressed in its
fixed global K-basis c, is the determinant ideal in the
transported local K-basis times the EXACT principal scalar.
No loss of normalization to a Picard class occurs. -/
theorem semilinearReferenceDetIdeal
    (b : Module.Basis (Fin n) F V)
    (c : Module.Basis (Fin n) K V)
    (L : Submodule R V) :
    detIdeal c L =
      Submodule.span R
        {semilinearReferenceDeterminantScalar sigma hAction b c} *
        detIdeal (b.mapCoeffs sigma hAction) L := by
  simpa only [semilinearReferenceDeterminantScalar,
    LinearEquiv.refl_apply] using
    (detIdeal_map_normalized
      (b.mapCoeffs sigma hAction) c
      (LinearEquiv.refl K V) L)

end SemilinearBasisDeterminant

end ArithCoh.Mumford.OriginalS6Divisor
