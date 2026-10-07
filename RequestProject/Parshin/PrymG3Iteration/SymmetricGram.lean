import RequestProject.Parshin.PrymKernelComparison.QuotientMetric
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
open scoped Matrix ComplexOrder
open ArithCoh.Parshin.PrymKernelComparison
namespace ArithCoh.Parshin.PrymG3Iteration

/-- Tensor Gram matrix in the ordered basis 00,01,10,11 for a rank-two
matrix with entries a,b,c,d. No Hermitian or positivity assumption is needed
for the algebraic identities. -/
def rankTwoTensorGram (a b c d : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![a*a,a*b,a*b,b*b; a*c,a*d,b*c,b*d;
     a*c,b*c,a*d,b*d; c*c,c*d,c*d,d*d]

/-- Symmetric lifts of the integral quotient generators: 00,(01+10)/2,11.
The fractions belong to the metric computation, not the integral lattice. -/
def symmetricLiftMatrix : Matrix (Fin 4) (Fin 3) ℂ :=
  !![1,0,0; 0,1/2,0; 0,1/2,0; 0,0,1]

def symmetricQuotientGram (a b c d : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![a*a,a*b,b*b; a*c,(a*d+b*c)/2,b*d; c*c,c*d,d*d]

theorem symmetric_lift_Gram (a b c d : ℂ) :
    symmetricLiftMatrix.conjTranspose * rankTwoTensorGram a b c d * symmetricLiftMatrix =
      symmetricQuotientGram a b c d := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [symmetricLiftMatrix,rankTwoTensorGram,symmetricQuotientGram,
      Matrix.mul_apply,Fin.sum_univ_succ,Matrix.conjTranspose_apply,map_ofNat] <;> ring

/-- These lifts are orthogonal to the antisymmetric relation. Interpreting
them as minimum-energy lifts additionally uses positivity of the tensor norm. -/
theorem symmetric_lift_orthogonal_relation (a b c d : ℂ) :
    symmetricLiftMatrix.conjTranspose *ᵥ
      (rankTwoTensorGram a b c d *ᵥ ![0,1,-1,0]) = 0 := by
  ext i
  fin_cases i <;>
    norm_num [symmetricLiftMatrix,rankTwoTensorGram,Matrix.mulVec,
      dotProduct,Fin.sum_univ_succ,Matrix.conjTranspose_apply,map_ofNat] <;> ring

/-- Actual quotient map by the antisymmetric relation in these coordinates. -/
def symmetricQuotientMatrix : Matrix (Fin 3) (Fin 4) ℂ :=
  !![1,0,0,0; 0,1,1,0; 0,0,0,1]

theorem symmetric_lift_section : symmetricQuotientMatrix*symmetricLiftMatrix=1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [symmetricQuotientMatrix,symmetricLiftMatrix,Matrix.mul_apply,
      Fin.sum_univ_succ,Matrix.one_apply]

theorem symmetric_lift_normal_matrix (a b c d : ℂ) :
    rankTwoTensorGram a b c d*symmetricLiftMatrix =
      symmetricQuotientMatrix.conjTranspose*symmetricQuotientGram a b c d := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [symmetricQuotientMatrix,symmetricLiftMatrix,rankTwoTensorGram,
      symmetricQuotientGram,Matrix.mul_apply,Fin.sum_univ_succ,
      Matrix.conjTranspose_apply] <;> ring

theorem symmetric_lift_maps_to (y : Fin 3 → ℂ) :
    symmetricQuotientMatrix *ᵥ (symmetricLiftMatrix *ᵥ y)=y := by
  rw [Matrix.mulVec_mulVec,symmetric_lift_section,Matrix.one_mulVec]

theorem symmetric_lift_energy (a b c d : ℂ) (y : Fin 3 → ℂ) :
    energy (rankTwoTensorGram a b c d) (symmetricLiftMatrix *ᵥ y) =
      energy (symmetricQuotientGram a b c d) y := by
  unfold energy
  rw [Matrix.mulVec_mulVec,symmetric_lift_normal_matrix,←Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec,Matrix.vecMul_conjTranspose,star_star,symmetric_lift_maps_to]

/-- The Gram matrix above realizes the actual least energy among all lifts,
whenever the supplied tensor Gram matrix is positive definite. -/
theorem symmetric_quotient_energy_isLeast (a b c d : ℂ)
    (hH : (rankTwoTensorGram a b c d).PosDef) (y : Fin 3 → ℂ) :
    IsLeast (energy (rankTwoTensorGram a b c d) ''
      {x | symmetricQuotientMatrix *ᵥ x=y})
      (energy (symmetricQuotientGram a b c d) y) := by
  constructor
  · exact ⟨symmetricLiftMatrix *ᵥ y,symmetric_lift_maps_to y,symmetric_lift_energy a b c d y⟩
  · rintro z ⟨x,hx,rfl⟩
    let l := symmetricLiftMatrix *ᵥ y
    have hl : symmetricQuotientMatrix *ᵥ l=y := symmetric_lift_maps_to y
    have hk : symmetricQuotientMatrix *ᵥ (x-l)=0 := by
      rw [Matrix.mulVec_sub,hx,hl,sub_self]
    have hn : rankTwoTensorGram a b c d *ᵥ l =
        symmetricQuotientMatrix.conjTranspose *ᵥ (symmetricQuotientGram a b c d *ᵥ y) := by
      dsimp [l]
      rw [Matrix.mulVec_mulVec,symmetric_lift_normal_matrix,←Matrix.mulVec_mulVec]
    have ho := kernel_normal_orthogonal symmetricQuotientMatrix (rankTwoTensorGram a b c d)
      l (x-l) (symmetricQuotientGram a b c d *ᵥ y) hk hn
    have he := energy_pythagoras _ hH.isHermitian l (x-l) ho
    have hp : 0 ≤ energy (rankTwoTensorGram a b c d) (x-l) :=
      (RCLike.nonneg_iff.mp (hH.posSemidef.dotProduct_mulVec_nonneg (x-l))).1
    have hsum : l+(x-l)=x := by abel
    rw [hsum] at he
    rw [←symmetric_lift_energy a b c d y]
    change energy (rankTwoTensorGram a b c d) l ≤ energy (rankTwoTensorGram a b c d) x
    linarith

theorem symmetric_Gram_determinant (a b c d : ℂ) :
    (symmetricQuotientGram a b c d).det=(a*d-b*c)^3/2 := by
  rw [Matrix.det_fin_three]
  simp [symmetricQuotientGram]
  ring

end ArithCoh.Parshin.PrymG3Iteration
