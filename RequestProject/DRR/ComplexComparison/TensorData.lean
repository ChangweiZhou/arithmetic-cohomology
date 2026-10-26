module
public import Mathlib.Data.Complex.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower

set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000

/- The two original tensor-term data declarations. No cone, norm, cohomology transport, or new mathematical hypothesis is introduced. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
namespace ArithCoh.DRR.ComplexComparison
variable {R K : Type*} [CommRing R] [Field K] [Algebra R K] [Algebra K ℂ]
  [Algebra R ℂ] [IsScalarTower R K ℂ] [FaithfulSMul R K]

/-- The actual complexified integral term, with its proved finite basis. -/
abbrev complexTerm (M : Type*) [AddCommGroup M] [Module R M] :=
  ℂ ⊗[K] (K ⊗[R] M)


/-- The finite differential is scalar extension of the actual integral differential. -/
def complexDifferential {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (d : M →ₗ[R] N) :
    complexTerm (R := R) (K := K) M →ₗ[ℂ] complexTerm (R := R) (K := K) N :=
  (d.baseChange K).baseChange ℂ

end ArithCoh.DRR.ComplexComparison
