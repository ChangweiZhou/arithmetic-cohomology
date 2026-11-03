module

public import RequestProject.Mumford.LocalPositiveNormRatioCore
public import RequestProject.Mumford.PositiveNormPrincipalConjugacyCore
public import RequestProject.Mumford.OriginalS6CanonicalTensorComparison

/-!
# The constructed finite-algebra norm in its principal K-coordinates

The norm below is the original localOriginalPositiveNormRatio built from
the actual B-linear multiplication. Its entire principal conjugacy and
K-coordinate formula are derived, rather than supplied as hypotheses.
Original arithmetic-curve H0 ideal identifications are a separate gate.
-/

@[expose] public section
noncomputable section
open scoped TensorProduct

namespace ArithCoh.Mumford.FiniteNormSquare

open ArithCoh.Mumford.OriginalS6Divisor

variable {R K B P T : Type*}
  [CommRing R] [IsDomain R] [IsLocalRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  [CommRing B] [Algebra R B] [Module.Finite R B]
  [AddCommGroup P] [Module B P] [Module R P] [IsScalarTower R B P]
  [AddCommGroup T] [Module B T] [Module R T] [IsScalarTower R B T]
  [Module.Invertible B P] {n : ℕ}

/-- Full principal conjugacy of the actual multiplication-induced norm.
Every geometric determinant coordinate comes from the original b and m. -/
theorem localOriginalPositiveNormRatio_principalConjugacy
    (b : Module.Basis (Fin n) R B) (m : P ⊗[B] P ≃ₗ[B] T)
    (dT dP dB : K) (hT : dT ≠ 0) (hP : dP ≠ 0) (hB : dB ≠ 0) :
    letI : Module.Free B P := invertible_free_of_finite_local (R := R) (B := B) P
    let e := freeInvertibleFrame (B := B) (P := P)
    let bP := frameBasis b e
    let bT := (frameBasis b (tensorFrame e e)).map (m.restrictScalars R)
    ((positiveFrameToPrincipalSource (detCoordinate bT) (detCoordinate bP)
      dT dP hT hP).symm.trans (localOriginalPositiveNormRatio b m)).trans
      (positiveFrameToPrincipalTarget (detCoordinate bP) (detCoordinate b)
        dP dB hP hB) =
      principalPositiveNormMap (R := R) dT dP dB hT hP hB := by
  letI : Module.Free B P := invertible_free_of_finite_local (R := R) (B := B) P
  let e := freeInvertibleFrame (B := B) (P := P)
  let bP := frameBasis b e
  let bT := (frameBasis b (tensorFrame e e)).map (m.restrictScalars R)
  apply positiveMap_principalConjugacy
    (detCoordinate bT) (detCoordinate bP) (detCoordinate b)
    dT dP dB hT hP hB (localOriginalPositiveNormRatio b m)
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
  simpa only [positiveFrameTensor, detCoordinate_symm_apply,
    one_smul, hdualP, hdualB] using
      (localOriginalPositiveNormRatio_generator b m)

/-- The original constructed norm has the forced reference scalar on every
integral source tensor after its actual determinant/principal transports. -/
theorem localOriginalPositiveNormRatio_principalEvaluation
    (b : Module.Basis (Fin n) R B) (m : P ⊗[B] P ≃ₗ[B] T)
    (dT dP dB : K) (hT : dT ≠ 0) (hP : dP ≠ 0) (hB : dB ≠ 0)
    (z : principalDetLine (R := R) dT ⊗[R]
      Module.Dual R (principalDetLine (R := R) dP)) :
    letI : Module.Free B P := invertible_free_of_finite_local (R := R) (B := B) P
    let e := freeInvertibleFrame (B := B) (P := P)
    let bP := frameBasis b e
    let bT := (frameBasis b (tensorFrame e e)).map (m.restrictScalars R)
    originalTensorDualFraction (principalDetLine (R := R) dP)
      (principalDetLine (R := R) dB) (principalDetFrame (R := R) dB hB 1)
      ((((positiveFrameToPrincipalSource (detCoordinate bT) (detCoordinate bP)
        dT dP hT hP).symm.trans (localOriginalPositiveNormRatio b m)).trans
        (positiveFrameToPrincipalTarget (detCoordinate bP) (detCoordinate b)
          dP dB hP hB)) z) =
      (dP ^ 2 / (dT * dB)) *
        originalTensorDualFraction (principalDetLine (R := R) dT)
          (principalDetLine (R := R) dP) (principalDetFrame (R := R) dP hP 1) z := by
  dsimp only
  rw [localOriginalPositiveNormRatio_principalConjugacy b m dT dP dB hT hP hB]
  exact originalTensorDualFraction_principalPositiveNorm dT dP dB hT hP hB z

end ArithCoh.Mumford.FiniteNormSquare
