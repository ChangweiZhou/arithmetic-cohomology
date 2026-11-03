module

public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.RingTheory.Localization.FractionRing

/-! Exact original positive source/target and principal-span coordinate
definitions, extracted without the original curve dependency closure. -/

@[expose] public section
noncomputable section
open scoped TensorProduct
namespace ArithCoh.Mumford.FiniteNormSquare

section PositiveLineCoordinates
variable {R X Y Z : Type*} [CommRing R]
  [AddCommGroup X] [Module R X]
  [AddCommGroup Y] [Module R Y]
  [AddCommGroup Z] [Module R Z]

/-- The local positive-ratio source in its genuine
determinant and CONTRAVARIANT dual coordinates. -/
noncomputable def positiveSourceCoordinates
    (eX : X ≃ₗ[R] R) (eY : Y ≃ₗ[R] R) :
    (X ⊗[R] Module.Dual R Y) ≃ₗ[R]
      (R ⊗[R] Module.Dual R R) :=
  TensorProduct.congr eX eY.symm.dualMap

/-- The positive-ratio target in the same reference tensor line. -/
noncomputable def positiveTargetCoordinates
    (eY : Y ≃ₗ[R] R) (eZ : Z ≃ₗ[R] R) :
    (Y ⊗[R] Module.Dual R Z) ≃ₗ[R]
      (R ⊗[R] Module.Dual R R) :=
  TensorProduct.congr eY eZ.symm.dualMap

end PositiveLineCoordinates

section PrincipalPositiveCoordinates
variable {R K X Y Z : Type*}
  [CommRing R] [IsDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K]
  [AddCommGroup X] [Module R X]
  [AddCommGroup Y] [Module R Y]
  [AddCommGroup Z] [Module R Z]

/-- The actual integral line spanning a nonzero determinant
reference scalar. Not a formal Picard-class representative. -/
abbrev principalDetLine (δ : K) := Submodule.span R {δ}

/-- Native normalized principal line equivalence:
1 maps to the ACTUAL determinant reference scalar δ. -/
noncomputable def principalDetFrame
    (δ : K) (hδ : δ ≠ 0) :
    R ≃ₗ[R] principalDetLine (R := R) δ :=
  LinearEquiv.toSpanNonzeroSingleton R K δ hδ

/-- Source Q2/Q1 in the exact original principal scalar coordinates.
The second factor is CONTRAVARIANT. -/
noncomputable def principalPositiveSourceCoordinates
    (δT δP : K) (hT : δT ≠ 0) (hP : δP ≠ 0) :
    (principalDetLine (R := R) δT ⊗[R]
      Module.Dual R (principalDetLine (R := R) δP))
       ≃ₗ[R] (R ⊗[R] Module.Dual R R) :=
  TensorProduct.congr
    (principalDetFrame (R := R) δT hT).symm
    (principalDetFrame (R := R) δP hP).dualMap

/-- Target norm(P)=P/B, with actual inverse-dual B orientation. -/
noncomputable def principalPositiveTargetCoordinates
    (δP δB : K) (hP : δP ≠ 0) (hB : δB ≠ 0) :
    (principalDetLine (R := R) δP ⊗[R]
      Module.Dual R (principalDetLine (R := R) δB))
       ≃ₗ[R] (R ⊗[R] Module.Dual R R) :=
  principalPositiveSourceCoordinates (R := R) δP δB hP hB

/-- Positive quotient comparison on exact principal IDEALS,
with no freely chosen correction scalar. Constructed from
actual principal coordinate frames and their duals. -/
noncomputable def principalPositiveNormMap
    (δT δP δB : K)
    (hT : δT ≠ 0) (hP : δP ≠ 0) (hB : δB ≠ 0) :
    (principalDetLine (R := R) δT ⊗[R]
      Module.Dual R (principalDetLine (R := R) δP)) ≃ₗ[R]
    (principalDetLine (R := R) δP ⊗[R]
      Module.Dual R (principalDetLine (R := R) δB)) :=
  (principalPositiveSourceCoordinates (R := R) δT δP hT hP).trans
    (principalPositiveTargetCoordinates (R := R) δP δB hP hB).symm

/-- The REAL source-to-original-ideal transport, built from
the actual local exterior determinant coordinates and the
ACTUAL nonzero reference scalars. No local norm is used
in constructing this independent source map. -/
noncomputable def positiveFrameToPrincipalSource
    (eT : X ≃ₗ[R] R) (eP : Y ≃ₗ[R] R)
    (δT δP : K) (hT : δT ≠ 0) (hP : δP ≠ 0) :
    (X ⊗[R] Module.Dual R Y) ≃ₗ[R]
      (principalDetLine (R := R) δT ⊗[R]
        Module.Dual R (principalDetLine (R := R) δP)) :=
  (positiveSourceCoordinates eT eP).trans
    (principalPositiveSourceCoordinates (R := R) δT δP hT hP).symm

/-- The analogous independent geometric norm target-to-principal
transport, with the actual inverse B-line dual. -/
noncomputable def positiveFrameToPrincipalTarget
    (eP : Y ≃ₗ[R] R) (eB : Z ≃ₗ[R] R)
    (δP δB : K) (hP : δP ≠ 0) (hB : δB ≠ 0) :
    (Y ⊗[R] Module.Dual R Z) ≃ₗ[R]
      (principalDetLine (R := R) δP ⊗[R]
        Module.Dual R (principalDetLine (R := R) δB)) :=
  (positiveTargetCoordinates eP eB).trans
    (principalPositiveTargetCoordinates (R := R) δP δB hP hB).symm

end PrincipalPositiveCoordinates
end ArithCoh.Mumford.FiniteNormSquare
