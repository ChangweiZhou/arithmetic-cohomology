module

public import RequestProject.Mumford.LocalFiniteNormSquare

/-! Exact original multiplication transport and its coefficient-one generator. -/

@[expose] public section
noncomputable section
open scoped TensorProduct
namespace ArithCoh.Mumford.FiniteNormSquare

section OriginalMultiplication

variable {R B P Q T : Type*}
  [CommRing R] [IsLocalRing R]
  [CommRing B] [Algebra R B] [Module.Finite R B]
  [AddCommGroup P] [Module B P] [Module R P] [IsScalarTower R B P]
  [AddCommGroup Q] [Module B Q] [Module R Q] [IsScalarTower R B Q]
  [AddCommGroup T] [Module B T] [Module R T] [IsScalarTower R B T]
  [Module.Invertible B P] [Module.Invertible B Q]
  {n : ℕ}

/-- The determinant of the ACTUAL multiplication target, compared to
the determinants of its coefficient modules.  The only additional
datum is a genuine B-linear multiplication map, not a determinant
line comparison. -/
def localNormSquareAlongMultiplication
    (b : Module.Basis (Fin n) R B)
    (m : P ⊗[B] Q ≃ₗ[B] T) :
    ((⋀[R]^n T) ⊗[R] (⋀[R]^n B)) ≃ₗ[R]
      ((⋀[R]^n P) ⊗[R] (⋀[R]^n Q)) :=
  (TensorProduct.congr
      (exteriorMapEquiv n (m.symm.restrictScalars R))
      (LinearEquiv.refl R (⋀[R]^n B))).trans
    (localFiniteNormSquare (P := P) (Q := Q) b)

/-- Independence is equality of integral maps on the same original
source and target, not equality of their classes in Pic(R). -/
theorem localNormSquareAlongMultiplication_basis_independent
    (b b' : Module.Basis (Fin n) R B)
    (m : P ⊗[B] Q ≃ₗ[B] T) :
    localNormSquareAlongMultiplication b' m =
      localNormSquareAlongMultiplication b m := by
  unfold localNormSquareAlongMultiplication
  rw [localFiniteNormSquare_basis_independent (P := P) (Q := Q) b b']

/-- The actual multiplication and the normalized finite norm square
carry the transported product-frame top wedge to the individual
top wedges, with **no residual scalar**. -/
theorem localNormSquareAlongMultiplication_generator
    (b : Module.Basis (Fin n) R B)
    (m : P ⊗[B] Q ≃ₗ[B] T)
    (e : P ≃ₗ[B] B) (f : Q ≃ₗ[B] B) :
    localNormSquareAlongMultiplication b m
      (detVector ((frameBasis b (tensorFrame e f)).map (m.restrictScalars R))
        ⊗ₜ[R] detVector b) =
      detVector (frameBasis b e) ⊗ₜ[R] detVector (frameBasis b f) := by
  change localFiniteNormSquare (P := P) (Q := Q) b
    ((exteriorMapEquiv n (m.symm.restrictScalars R)
      (detVector ((frameBasis b (tensorFrame e f)).map (m.restrictScalars R))))
       ⊗ₜ[R] detVector b) = _
  rw [exteriorMapEquiv_detVector]
  have hFrames :
      ((frameBasis b (tensorFrame e f)).map (m.restrictScalars R)).map
          (m.symm.restrictScalars R) =
        frameBasis b (tensorFrame e f) := by
    ext i
    simp only [Module.Basis.map_apply, LinearEquiv.restrictScalars_apply,
      LinearEquiv.symm_apply_apply]
  rw [hFrames, localFiniteNormSquare_eq b e f, finiteNormSquare_generator]

end OriginalMultiplication

end ArithCoh.Mumford.FiniteNormSquare
