module
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.LinearAlgebra.TensorProduct.Quotient

/-! The algebraic comparison behind the actual sheaf definition i*I.
It is a genuine tensor/quotient equivalence, not an assumed local identification. -/
@[expose] public section
noncomputable section
open scoped TensorProduct
namespace ArithCoh.RelativeCanonical
variable {B : Type*} [CommRing B]

/-- Extension of scalars of the ideal to the quotient is its conormal module. -/
def quotientTensorConormalEquiv (I : Ideal B) :
    ((B ⧸ I) ⊗[B] I) ≃ₗ[B] I.Cotangent :=
  TensorProduct.quotTensorEquivQuotSMul I I

@[simp] theorem quotientTensorConormalEquiv_generator (I : Ideal B) (a : B) (x : I) :
    quotientTensorConormalEquiv I (Ideal.Quotient.mk I a ⊗ₜ[B] x) =
      I.toCotangent (a • x) :=
  TensorProduct.quotTensorEquivQuotSMul_mk_tmul I a x

/-- The same canonical comparison is linear over the actual quotient ring. -/
def quotientTensorConormalEquivOverQuotient (I : Ideal B) :
    ((B ⧸ I) ⊗[B] I) ≃ₗ[B ⧸ I] I.Cotangent where
  __ := (quotientTensorConormalEquiv I).toAddEquiv
  map_smul' a x := by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact (quotientTensorConormalEquiv I).map_smul b x

end ArithCoh.RelativeCanonical
