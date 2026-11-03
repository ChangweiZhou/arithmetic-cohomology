module

public import RequestProject.Mumford.FiniteNormMultiplicationCore
public import RequestProject.Mumford.PositiveNormRatioCore

/-! Exact original positive finite-algebra norm and its genuine multiplication-frame generator. -/

@[expose] public section
noncomputable section
open scoped TensorProduct
namespace ArithCoh.Mumford.FiniteNormSquare

section ActualFiniteLocalAlgebra

variable {R B P T : Type*}
  [CommRing R] [IsLocalRing R]
  [CommRing B] [Algebra R B] [Module.Finite R B]
  [AddCommGroup P] [Module B P] [Module R P] [IsScalarTower R B P]
  [AddCommGroup T] [Module B T] [Module R T] [IsScalarTower R B T]
  [Module.Invertible B P]
  {n : ℕ}

/-- The actual **integral positive finite norm** of P, expressed
through the determinant of the original product-section module T.
Both determinant lines are invertible because the finite B-algebra
and P become free over the local base; no arbitrary determinant-line
trivialization is an input. -/
def localOriginalPositiveNormRatio
    (b : Module.Basis (Fin n) R B)
    (m : P ⊗[B] P ≃ₗ[B] T) :
    ((⋀[R]^n T) ⊗[R] Module.Dual R (⋀[R]^n P)) ≃ₗ[R]
      ((⋀[R]^n P) ⊗[R] Module.Dual R (⋀[R]^n B)) := by
  letI : Module.Free B P := invertible_free_of_finite_local (R := R) (B := B) P
  let e : P ≃ₗ[B] B := freeInvertibleFrame (P := P)
  letI : Module.Invertible R (⋀[R]^n P) :=
    Module.Invertible.congr (detCoordinate (frameBasis b e)).symm
  letI : Module.Invertible R (⋀[R]^n B) :=
    Module.Invertible.congr (detCoordinate b).symm
  exact ratioFromNormSquare
    (localNormSquareAlongMultiplication (P := P) (Q := P) b m)

/-- The positive quotient-line map is the SAME canonical map for
any two auxiliary local bases of the finite-flat divisor algebra.
The dual-line cancellation is fixed; only the already proved local
norm square varies with the basis, and that variation is trivial. -/
theorem localOriginalPositiveNormRatio_basis_independent
    (b b' : Module.Basis (Fin n) R B)
    (m : P ⊗[B] P ≃ₗ[B] T) :
    localOriginalPositiveNormRatio b' m =
      localOriginalPositiveNormRatio b m := by
  letI : Module.Free B P :=
    invertible_free_of_finite_local (R := R) (B := B) P
  let e : P ≃ₗ[B] B := freeInvertibleFrame (P := P)
  letI : Module.Invertible R (⋀[R]^n P) :=
    Module.Invertible.congr (detCoordinate (frameBasis b e)).symm
  letI : Module.Invertible R (⋀[R]^n B) :=
    Module.Invertible.congr (detCoordinate b).symm
  unfold localOriginalPositiveNormRatio
  exact congrArg ratioFromNormSquare
    (localNormSquareAlongMultiplication_basis_independent
      (P := P) (Q := P) b b' m)

end ActualFiniteLocalAlgebra

section ActualGeometricMultiplication

variable {R B P T : Type*}
  [CommRing R] [IsLocalRing R]
  [CommRing B] [Algebra R B] [Module.Finite R B]
  [AddCommGroup P] [Module B P] [Module R P] [IsScalarTower R B P]
  [AddCommGroup T] [Module B T] [Module R T] [IsScalarTower R B T]
  [Module.Invertible B P]
  {n : ℕ}

/-- The actual local *positive* norm map sends exactly the
original geometric product-frame determinant generator,
paired with the true dual P-frame coordinate functional,
to the coefficient determinant generator paired with
the true dual B-frame coordinate functional.

All frames come from the original finite B-algebra and
the actual multiplication m. Their duals are the native
`detCoordinate` maps evaluated on `detVector`, so the
coefficient of this positive Q2/Q1 map is precisely ONE. -/
theorem localOriginalPositiveNormRatio_generator
    (b : Module.Basis (Fin n) R B)
    (m : P ⊗[B] P ≃ₗ[B] T) :
    letI : Module.Free B P :=
      invertible_free_of_finite_local (R := R) (B := B) P
    let e := freeInvertibleFrame (B := B) (P := P)
    let bP := frameBasis b e
    let bT := (frameBasis b (tensorFrame e e)).map
      (m.restrictScalars R)
    localOriginalPositiveNormRatio b m
      (detVector bT ⊗ₜ[R]
        (detCoordinate bP).toLinearMap) =
      detVector bP ⊗ₜ[R] (detCoordinate b).toLinearMap := by
  letI : Module.Free B P :=
    invertible_free_of_finite_local (R := R) (B := B) P
  let e := freeInvertibleFrame (B := B) (P := P)
  let bP := frameBasis b e
  let bT := (frameBasis b (tensorFrame e e)).map
    (m.restrictScalars R)
  letI : Module.Invertible R (⋀[R]^n P) :=
    Module.Invertible.congr (detCoordinate bP).symm
  letI : Module.Invertible R (⋀[R]^n B) :=
    Module.Invertible.congr (detCoordinate b).symm
  have hSquare :
      localNormSquareAlongMultiplication b m
        (detVector bT ⊗ₜ[R] detVector b) =
          detVector bP ⊗ₜ[R] detVector bP :=
    localNormSquareAlongMultiplication_generator b m e e
  change ratioFromNormSquare
      (localNormSquareAlongMultiplication b m)
        (detVector bT ⊗ₜ[R] (detCoordinate bP).toLinearMap) =
      detVector bP ⊗ₜ[R] (detCoordinate b).toLinearMap
  exact ratioFromNormSquare_generator
    (localNormSquareAlongMultiplication b m)
    (detVector bT) (detVector bP) (detVector b)
    (detCoordinate bP).toLinearMap
    (detCoordinate b).toLinearMap hSquare
    (detCoordinate_detVector bP)
    (detCoordinate_detVector b)

end ActualGeometricMultiplication

end ArithCoh.Mumford.FiniteNormSquare
