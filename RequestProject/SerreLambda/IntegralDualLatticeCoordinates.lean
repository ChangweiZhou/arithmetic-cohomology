module

public import RequestProject.SerreLambda.IntegralDualDeterminant

/-!
# Evaluation coordinates of integral reversed-dual determinant lines

Multiplication identifies the actual inverse determinant lattice with the
ordinary integral dual. In these coordinates, bidual evaluation has scalar
one, and raw reversal preserves the scalar coordinate of every tensor.
No arbitrary linear equivalence or principal-ideal representative is used.
-/

@[expose] public section
noncomputable section

open scoped TensorProduct

namespace ArithCoh.SerreLambda

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K] [FaithfulSMul R K]

/-- The integral tensor evaluation becomes actual multiplication in the
fraction field after the faithful structural map. -/
theorem tensorInvEquiv_coordinate (I : (Submodule R K)ˣ)
    (x : ↥(I : Submodule R K))
    (y : ↥((I⁻¹ : (Submodule R K)ˣ) : Submodule R K)) :
    algebraMap R K (Submodule.tensorInvEquiv I (x ⊗ₜ[R] y)) = (x : K) * y := by
  change (Algebra.linearMap R K)
    ((LinearEquiv.ofInjective (Algebra.linearMap R K)
      (FaithfulSMul.algebraMap_injective R K)).symm _) = (x : K) * y
  exact LinearEquiv.ofInjective_symm_apply _ _

/-- Evaluation of an inverse-lattice element is multiplication, including
its precise coefficient in `K`. -/
theorem inverseLatticeDual_coordinate (I : (Submodule R K)ˣ)
    (y : ↥((I⁻¹ : (Submodule R K)ˣ) : Submodule R K))
    (x : ↥(I : Submodule R K)) :
    algebraMap R K (inverseLatticeDual I y x) = (x : K) * y :=
  tensorInvEquiv_coordinate I x y

/-- Converting ordinary bidual evaluation back into the double inverse
lattice returns the original scalar, with coefficient exactly one. -/
theorem inverseLatticeDual_symm_bidual_coordinate (I : (Submodule R K)ˣ)
    (x : ↥(I : Submodule R K)) :
    ((inverseLatticeDual I⁻¹).symm (determinantBidualEvaluation I x) : K) = x := by
  let x' : ↥(((I⁻¹)⁻¹ : (Submodule R K)ˣ) : Submodule R K) :=
    ⟨x, by simpa only [inv_inv] using x.2⟩
  have he : inverseLatticeDual I⁻¹ x' = determinantBidualEvaluation I x := by
    apply LinearMap.ext
    intro y
    apply FaithfulSMul.algebraMap_injective R K
    rw [inverseLatticeDual_coordinate, determinantBidualEvaluation_apply,
      inverseLatticeDual_coordinate]
    exact mul_comm _ _
  rw [← he, LinearEquiv.symm_apply_apply]

/-- The coordinate of a pure tensor is the first scalar times the
inverse-lattice scalar of the dual form. -/
@[simp] theorem lambdaLatticeEquiv_tmul_coordinate (I0 I1 : (Submodule R K)ˣ)
    (x : ↥(I0 : Submodule R K)) (φ : Module.Dual R I1) :
    (lambdaLatticeEquiv I0 I1 (x ⊗ₜ[R] φ) : K) =
      (x : K) * ((inverseLatticeDual I1).symm φ : K) := rfl

/-- Raw reversed-dual evaluation preserves coordinates on the actual tensor
line. The separate differential-rank correction is therefore its only sign. -/
theorem lambdaReversalDualRaw_coordinate (I0 I1 : (Submodule R K)ˣ)
    (x : LambdaLine I0 I1) :
    (lambdaLatticeEquiv I1⁻¹ I0⁻¹ (lambdaReversalDualRaw I0 I1 x) : K) =
      (lambdaLatticeEquiv I0 I1 x : K) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, Submodule.coe_zero]
  | tmul x φ =>
    rw [lambdaReversalDualRaw_tmul, lambdaLatticeEquiv_tmul_coordinate,
      lambdaLatticeEquiv_tmul_coordinate, inverseLatticeDual_symm_bidual_coordinate,
      mul_comm]
  | add x y hx hy =>
    simp only [map_add, Submodule.coe_add, hx, hy]

end ArithCoh.SerreLambda
