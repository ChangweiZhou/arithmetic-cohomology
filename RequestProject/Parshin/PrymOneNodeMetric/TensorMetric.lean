module
public import RequestProject.Parshin.PrymOneNodeMetric.SymmetricSquare
public import Mathlib.LinearAlgebra.Matrix.Kronecker
set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.PrymOneNodeMetric

/-- Inclusion of symmetric tensors in the tensor square, with the mixed
product represented by the average of the two off-diagonal tensor vectors. -/
def symmetricTensorInclusion : Matrix (Fin 2 × Fin 2) (Fin 3) ℂ := fun p =>
  ![if p = (0,0) then 1 else 0,
    if p = (0,1) ∨ p = (1,0) then 1/2 else 0,
    if p = (1,1) then 1 else 0]

/-- The displayed symmetric-square Gram formula is actually the restriction
of the tensor-product Gram matrix to these symmetric tensors. -/
theorem symmetricSquareGram_tensor_restriction (H : Matrix (Fin 2) (Fin 2) ℂ) :
    symmetricSquareGram H = symmetricTensorInclusion.conjTranspose *
      Matrix.kronecker H H * symmetricTensorInclusion := by
  ext i j
  have ht : (starRingEnd ℂ) (2:ℂ) = 2 := map_ofNat _ _
  fin_cases i <;> fin_cases j <;>
    simp [symmetricSquareGram,symmetricTensorInclusion,Matrix.mul_apply,
      Matrix.conjTranspose_apply,Fintype.sum_prod_type,
      Fin.sum_univ_succ,ht] <;> ring

theorem symmetricSquareGram_hermitian (H : Matrix (Fin 2) (Fin 2) ℂ)
    (hH : H.IsHermitian) : (symmetricSquareGram H).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  have h00 := hH.apply 0 0
  have h01 := hH.apply 0 1
  have h10 := hH.apply 1 0
  have h11 := hH.apply 1 1
  fin_cases i <;> fin_cases j <;>
    simp [symmetricSquareGram,h00,h01,h10,h11]
  ring

/-- No coordinate is lost by the tensor-quotient convention. -/
theorem symmetricTensorInclusion_injective :
    Function.Injective symmetricTensorInclusion.mulVec := by
  intro u v he
  have h00 := congrFun he (0,0)
  have h01 := congrFun he (0,1)
  have h11 := congrFun he (1,1)
  simp [symmetricTensorInclusion,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] at h00 h01 h11
  ext i
  fin_cases i
  · exact h00
  · exact h01
  · exact h11

end ArithCoh.Parshin.PrymOneNodeMetric
