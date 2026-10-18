module

public import RequestProject.Mumford.FiniteNormPositiveCoordinateConjugacy

/-!
# G1.8: FULL local positive finite norm MAP is identity in integral frame coordinates

The original local geometry supplies a finite R-algebra B, an
invertible B-module P, an actual B-linear multiplication
m : P tensor_B P ~= T, and a finite R-basis b of B.

The native positive norm line equivalence
  localOriginalPositiveNormRatio b m :
    det_R(T) tensor (det_R(P))^dual
      ~= det_R(P) tensor (det_R(B))^dual
has already been shown to send the *geometrically induced*
top-wedge/dual frame generator to the target generator,
with coefficient exactly 1.

A generator identity alone is not a map equality. Reuse the
newly proved `tensorDualSelf_linearMap_ext`:

  in the EXACT determinant and inverse-dual coordinates
  `detCoordinate bT`, `detCoordinate bP`,
  `detCoordinate b`, the ENTIRE actual integral positive
  norm equivalence becomes the identity map on
      R tensor_R Dual_R R.

There is no Picard-class hypothesis or freely chosen
determinant line map in this statement. This really
conjugates the constructed geometric norm isomorphism,
and the inverse-dual signs are intrinsic to the native
`LinearEquiv.dualMap` coordinate transport.

The next original-Cartier specialization applies this to
B_v/P'_v/T'_v from the ORIGINAL S6 arithmetic curve,
then conjugates again to the ORIGINAL fixed K-reference
determinant ideals with the already constructed
deltaB/deltaP/deltaT scalars.

SOURCE CANDIDATE; no Lean/Lake/Actions/axiom audit.
-/

@[expose] public section
noncomputable section
open scoped TensorProduct

namespace ArithCoh.Mumford.FiniteNormSquare

section RealGeometricPositiveNorm

variable {R B P T : Type*}
  [CommRing R] [IsLocalRing R]
  [CommRing B] [Algebra R B] [Module.Finite R B]
  [AddCommGroup P] [Module B P] [Module R P] [IsScalarTower R B P]
  [AddCommGroup T] [Module B T] [Module R T] [IsScalarTower R B T]
  [Module.Invertible B P]
  {n : ℕ}

/-- The actual positive norm map is the full identity after
transport through the *actual* local geometric determinant and
contravariant dual coordinates. No auxiliary scalar correction
is chosen. This is equality of R-LINEAR EQUIVALENCES.

The local B-basis and original multiplication m completely
determine all three determinant coordinates. -/
theorem localOriginalPositiveNormRatio_coordinateConjugacy
    (b : Module.Basis (Fin n) R B)
    (m : P ⊗[B] P ≃ₗ[B] T) :
    letI : Module.Free B P :=
      invertible_free_of_finite_local (R := R) (B := B) P
    let e := freeInvertibleFrame (B := B) (P := P)
    let bP := frameBasis b e
    let bT := (frameBasis b (tensorFrame e e)).map
      (m.restrictScalars R)
    (((positiveSourceCoordinates (detCoordinate bT)
        (detCoordinate bP)).symm.trans
      (localOriginalPositiveNormRatio b m)).trans
      (positiveTargetCoordinates (detCoordinate bP)
        (detCoordinate b))) =
      LinearEquiv.refl R (R ⊗[R] Module.Dual R R) := by
  letI : Module.Free B P :=
    invertible_free_of_finite_local (R := R) (B := B) P
  let e := freeInvertibleFrame (B := B) (P := P)
  let bP := frameBasis b e
  let bT := (frameBasis b (tensorFrame e e)).map
    (m.restrictScalars R)
  have hdualP :
      (detCoordinate bP).dualMap (LinearMap.id : Module.Dual R R) =
        (detCoordinate bP).toLinearMap := by
    apply LinearMap.ext
    intro x
    rfl
  have hdualB :
      (detCoordinate b).dualMap (LinearMap.id : Module.Dual R R) =
        (detCoordinate b).toLinearMap := by
    apply LinearMap.ext
    intro x
    rfl
  have hsource :
      positiveFrameTensor (detCoordinate bT) (detCoordinate bP) =
        detVector bT ⊗ₜ[R] (detCoordinate bP).toLinearMap := by
    simp [positiveFrameTensor, detCoordinate_symm_apply, hdualP]
  have htarget :
      positiveFrameTensor (detCoordinate bP) (detCoordinate b) =
        detVector bP ⊗ₜ[R] (detCoordinate b).toLinearMap := by
    simp [positiveFrameTensor, detCoordinate_symm_apply, hdualB]
  have hgen := localOriginalPositiveNormRatio_generator b m
  exact positiveMap_coordinateConjugacy
    (detCoordinate bT) (detCoordinate bP) (detCoordinate b)
    (localOriginalPositiveNormRatio b m)
    (by simpa only [hsource, htarget] using hgen)

end RealGeometricPositiveNorm

end ArithCoh.Mumford.FiniteNormSquare
