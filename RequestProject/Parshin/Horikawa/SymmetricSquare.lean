module
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic
set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators
namespace ArithCoh.Parshin.Horikawa
variable {R : Type*} [CommRing R]
/-- Monomial order: x², xy, xz, y², yz, z². Coefficients are for
substitution by the rows of M, including the cross-term factors of two. -/
def symmetricSquare (M : Matrix (Fin 3) (Fin 3) R) : Matrix (Fin 6) (Fin 6) R :=
  !![M 0 0^2,2*M 0 0*M 0 1,2*M 0 0*M 0 2,M 0 1^2,2*M 0 1*M 0 2,M 0 2^2;
     M 0 0*M 1 0,M 0 0*M 1 1+M 0 1*M 1 0,M 0 0*M 1 2+M 0 2*M 1 0,M 0 1*M 1 1,M 0 1*M 1 2+M 0 2*M 1 1,M 0 2*M 1 2;
     M 0 0*M 2 0,M 0 0*M 2 1+M 0 1*M 2 0,M 0 0*M 2 2+M 0 2*M 2 0,M 0 1*M 2 1,M 0 1*M 2 2+M 0 2*M 2 1,M 0 2*M 2 2;
     M 1 0^2,2*M 1 0*M 1 1,2*M 1 0*M 1 2,M 1 1^2,2*M 1 1*M 1 2,M 1 2^2;
     M 1 0*M 2 0,M 1 0*M 2 1+M 1 1*M 2 0,M 1 0*M 2 2+M 1 2*M 2 0,M 1 1*M 2 1,M 1 1*M 2 2+M 1 2*M 2 1,M 1 2*M 2 2;
     M 2 0^2,2*M 2 0*M 2 1,2*M 2 0*M 2 2,M 2 1^2,2*M 2 1*M 2 2,M 2 2^2]

theorem symmetric_square_det (M : Matrix (Fin 3) (Fin 3) R) :
    (symmetricSquare M).det = M.det^4 := by
  simp [symmetricSquare,Matrix.det_succ_row_zero,Fin.sum_univ_succ,
    Matrix.det_fin_three,Matrix.det_fin_two,Matrix.det_unique,
    Matrix.submatrix_apply,Fin.succAbove,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val_two]
  ring

def quadraticMonomials (x : Fin 3 → R) : Fin 6 → R :=
  ![x 0^2,x 0*x 1,x 0*x 2,x 1^2,x 1*x 2,x 2^2]

theorem symmetric_square_substitution (M : Matrix (Fin 3) (Fin 3) R) (x : Fin 3 → R) :
    (symmetricSquare M).mulVec (quadraticMonomials x) = quadraticMonomials (M.mulVec x) := by
  ext i; fin_cases i <;> simp [symmetricSquare,quadraticMonomials,Matrix.mulVec,dotProduct,
    Fin.sum_univ_succ,Matrix.cons_val_two] <;> ring
end ArithCoh.Parshin.Horikawa
