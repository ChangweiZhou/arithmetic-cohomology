module

public import Mathlib.RingTheory.PicardGroup

/-! The integral tensor/dual determinant carrier and its multiplication
coordinate, extracted without changing its definitions from
IntegralTwoTermDeterminantTransport. No cone or Picard-class result is needed. -/

@[expose] public section
noncomputable section
open scoped TensorProduct
namespace ArithCoh.SerreLambda
variable {R K : Type*} [CommRing R] [Field K] [Algebra R K]
variable [FaithfulSMul R K]

/-- The canonical inverse-ideal/dual identification is induced by evaluation
through multiplication. -/
def inverseLatticeDual (I : (Submodule R K)ˣ) :
    (I⁻¹ : (Submodule R K)ˣ) ≃ₗ[R] Module.Dual R I :=
  Module.Invertible.linearEquivDual
    ((TensorProduct.comm R (I⁻¹ : (Submodule R K)ˣ) I).trans (Submodule.tensorInvEquiv I))

/-- The actual two-term determinant line, including the ordinary linear dual
of the negative-degree determinant lattice. -/
abbrev LambdaLine (I0 I1 : (Submodule R K)ˣ) := I0 ⊗[R] Module.Dual R I1

/-- Multiplication and dual evaluation identify the tensor line with its
fractional-lattice coordinates. -/
def lambdaLatticeEquiv (I0 I1 : (Submodule R K)ˣ) :
    LambdaLine I0 I1 ≃ₗ[R] (I0 * I1⁻¹ : (Submodule R K)ˣ) :=
  (TensorProduct.congr (LinearEquiv.refl R I0) (inverseLatticeDual I1).symm).trans
    (Submodule.tensorEquivMul I0 I1⁻¹)

end ArithCoh.SerreLambda
