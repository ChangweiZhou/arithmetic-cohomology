module

public import Mathlib.RingTheory.TensorProduct.Free
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! A normalized linear functional on a rank-one module becomes an
isomorphism after scalar extension to a field. The map is the actual
base-change lift of that functional. -/

@[expose] public noncomputable section

open scoped TensorProduct

namespace ArithCoh.Archimedean

variable {R F M : Type*} [CommRing R] [Field F] [Algebra R F]
  [AddCommGroup M] [Module R M]

/-- A one-element module basis gives dimension one after scalar extension. -/
theorem scalarExtension_finrank_one (b : Module.Basis (Fin 1) R M) :
    Module.finrank F (F ⊗[R] M) = 1 := by
  simpa only [Fintype.card_fin] using
    Module.finrank_eq_card_basis (Algebra.TensorProduct.basis F b)

/-- Normalization at a genuine vector proves surjectivity; dimension one
then proves injectivity of the same base-change map. -/
theorem scalarExtension_lift_bijective (b : Module.Basis (Fin 1) R M)
    (l : M →ₗ[R] F) (v : M) (hv : l v = 1) :
    Function.Bijective (l.liftBaseChange F) := by
  letI : FiniteDimensional F (F ⊗[R] M) :=
    (Algebra.TensorProduct.basis F b).finiteDimensional_of_finite
  have hsurj : Function.Surjective (l.liftBaseChange F) := by
    intro c
    refine ⟨c ⊗ₜ[R] v, ?_⟩
    rw [LinearMap.liftBaseChange_tmul, hv, smul_eq_mul, mul_one]
  have hdim : Module.finrank F (F ⊗[R] M) = Module.finrank F F := by
    rw [scalarExtension_finrank_one b, Module.finrank_self]
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hsurj,
    hsurj⟩

/-- The scalar-extended functional, bundled with its proved inverse. -/
def scalarExtensionNormalizedEquiv (b : Module.Basis (Fin 1) R M)
    (l : M →ₗ[R] F) (v : M) (hv : l v = 1) : (F ⊗[R] M) ≃ₗ[F] F :=
  LinearEquiv.ofBijective (l.liftBaseChange F)
    (scalarExtension_lift_bijective b l v hv)

theorem scalarExtensionNormalizedEquiv_tmul (b : Module.Basis (Fin 1) R M)
    (l : M →ₗ[R] F) (v : M) (hv : l v = 1) (c : F) (w : M) :
    scalarExtensionNormalizedEquiv b l v hv (c ⊗ₜ[R] w) = c * l w := rfl

end ArithCoh.Archimedean
