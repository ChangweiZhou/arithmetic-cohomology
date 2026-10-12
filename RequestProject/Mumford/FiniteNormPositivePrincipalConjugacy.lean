module

public import RequestProject.Mumford.FiniteNormPositiveGeometricConjugacy
public import RequestProject.Mumford.OriginalS6HeightOneNormReferenceScalars
public import Mathlib.LinearAlgebra.Span.Basic

/-!
# G1.8: conjugate the ACTUAL positive norm LINE MAP to principal determinant ideals

The geometric finite-flat norm is now known (at source level) to be
the identity as an ACTUAL linear equivalence in its genuine local
determinant/dual coordinates; this comes from the original
coefficient-one norm generator and the exact cyclic rank-one
tensor-dual module.

For arbitrary NONZERO actual determinant reference scalars
  δT, δP, δB : K,
the ORIGINAL integral S6 local lines are genuine principal
S-submodules of K:
  I_T = span_S{δT}, I_P = span_S{δP}, I_B = span_S{δB}.

This file constructs their actual S-linear principal coordinate
equivalences directly from the native
  LinearEquiv.toSpanNonzeroSingleton S K δ hδ.
It then builds the honest positive source/target coordinates
with the forced CONTRAVARIANT dual maps:

  I_T tensor_S (Dual I_P)  ~=  S tensor_S (Dual S),
  I_P tensor_S (Dual I_B)  ~=  S tensor_S (Dual S).

Next we construct true source/target line equivalences from
the local geometric exterior lines by composing the original
detCoordinate frame maps with these principal coordinates.

**Main theorem:** if the actual positive norm s is the
constructed geometric map normalized on the actual frame,
then conjugating s by these honest source/target
line equivalences gives EXACTLY the principal-ideal
positive norm map:

  FrameToPrincipalSource.symm ; s ; FrameToPrincipalTarget
     = PrincipalSourceCoord ; PrincipalTargetCoord.symm.

This is equality of the FULL S-linear maps; the proof
is an algebraic consequence of the PREVIOUSLY PROVED
local norm full-coordinate conjugacy, not a newly supplied
norm comparison or just a Picard-class identity.

The scalar δT,δP,δB is retained in the definitions of
the actual source/target equivalences. Its generic K-ratio
is δP²/(δT δB), which was separately computed from the
ACTUAL original Cartier frames and original S6 bases.
The original-S6 specialization must identify those
principal modules with the already proved
span_Rv(original Q2/Q1/B), without changing the maps.

No global Deligne pairing, Mumford-13, vertical orders
or metric identity is claimed. SOURCE-ONLY candidate.
No compilation, Lake, Actions or axiom audit.
-/

@[expose] public section
noncomputable section
open scoped TensorProduct

namespace ArithCoh.Mumford.FiniteNormSquare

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

/-- **FULL map-level positive norm conjugacy on original principal
determinant ideals.** Given the actual geometric generator identity,
the map on every element is forced; the proof does not assume any
norm-line square, and retains all three reference scalars.

In the original Cartier application δB/δP/δT will be computed
from the ACTUAL S6 bases, not externally provided units. -/
theorem positiveMap_principalConjugacy
    (eT : X ≃ₗ[R] R) (eP : Y ≃ₗ[R] R) (eB : Z ≃ₗ[R] R)
    (δT δP δB : K)
    (hT : δT ≠ 0) (hP : δP ≠ 0) (hB : δB ≠ 0)
    (s : (X ⊗[R] Module.Dual R Y) ≃ₗ[R]
      (Y ⊗[R] Module.Dual R Z))
    (hgen : s (positiveFrameTensor eT eP) =
      positiveFrameTensor eP eB) :
    ((positiveFrameToPrincipalSource eT eP δT δP hT hP).symm.trans s).trans
      (positiveFrameToPrincipalTarget eP eB δP δB hP hB) =
        principalPositiveNormMap (R := R) δT δP δB hT hP hB := by
  have hCoord := positiveMap_coordinateConjugacy eT eP eB s hgen
  have hUnit (x : R ⊗[R] Module.Dual R R) :
      positiveTargetCoordinates eP eB
        (s ((positiveSourceCoordinates eT eP).symm x)) = x := by
    exact LinearEquiv.congr_fun hCoord x
  apply LinearEquiv.ext
  intro z
  simp only [positiveFrameToPrincipalSource,
    positiveFrameToPrincipalTarget, principalPositiveNormMap,
    LinearEquiv.trans_apply, LinearEquiv.symm_trans_apply]
  rw [hUnit]

end PrincipalPositiveCoordinates

end ArithCoh.Mumford.FiniteNormSquare
