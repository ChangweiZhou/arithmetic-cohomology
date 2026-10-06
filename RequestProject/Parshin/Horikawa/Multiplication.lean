module
public import RequestProject.Parshin.Horikawa.SymmetricSquare
public import RequestProject.Parshin.Horikawa.Local
public import Mathlib.LinearAlgebra.Matrix.Rank
set_option autoImplicit false
set_option maxHeartbeats 4000000
@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators
namespace ArithCoh.Parshin.Horikawa
variable {R : Type*} [CommRing R]

def canonicalMultiplication (s : R) : Matrix (Fin 6) (Fin 6) R :=
  !![1,0,0,0,0,0;0,1,0,0,0,0;0,0,1,0,0,1;0,0,0,1,0,0;0,0,0,0,1,0;0,0,0,0,0,s]
def columnOperation : Matrix (Fin 6) (Fin 6) R :=
  !![1,0,0,0,0,0;0,1,0,0,0,0;0,0,1,0,0,-1;0,0,0,1,0,0;0,0,0,0,1,0;0,0,0,0,0,1]

theorem canonical_multiplication_diagonal (s : R) :
    canonicalMultiplication s*columnOperation = diagonal ![1,1,1,1,1,s] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [canonicalMultiplication,columnOperation,Matrix.mul_apply,Fin.sum_univ_succ,
      Matrix.diagonal_apply,Matrix.cons_val_two]

theorem column_operation_det : (columnOperation (R := R)).det = 1 := by
  simp [columnOperation,Matrix.det_succ_row_zero,Fin.sum_univ_succ,Matrix.det_unique,
    Matrix.submatrix_apply,Fin.succAbove,Matrix.cons_val_two]

theorem canonical_multiplication_det (s : R) : (canonicalMultiplication s).det = s := by
  have h := congrArg Matrix.det (canonical_multiplication_diagonal s)
  rw [Matrix.det_mul,column_operation_det,mul_one,Matrix.det_diagonal] at h
  simpa [Fin.prod_univ_succ,Matrix.cons_val_two] using h

theorem canonical_multiplication_order (order : R → ℤ) (s : R) :
    order (canonicalMultiplication s).det = order s := by
  rw [canonical_multiplication_det]

theorem pure_frame_character (A : Matrix (Fin 3) (Fin 3) R) :
    (A.det • A).det = A.det^4 := by
  rw [Matrix.det_smul]; simp only [Fintype.card_fin,smul_eq_mul]; ring

theorem hyperelliptic_order_test (N : ℤ) : 28*N = 9*(3*N)+N ∧ (4/3:ℚ)*(36*N)-12*(4*N) = 0 := by
  constructor <;> push_cast <;> ring

theorem hyperelliptic_multiplication_rank :
    (canonicalMultiplication (0:ℚ)).rank = 5 := by
  have hr := Matrix.rank_mul_eq_left_of_isUnit_det (columnOperation (R := ℚ))
    (canonicalMultiplication (0:ℚ)) (by rw [column_operation_det]; exact isUnit_one)
  rw [canonical_multiplication_diagonal,Matrix.rank_diagonal] at hr
  have hc : Fintype.card {i : Fin 6 // (![1,1,1,1,1,(0:ℚ)] i) ≠ 0} = 5 := by decide
  rw [hc] at hr
  exact hr.symm

/-- The determinant order is deduced from the actual multiplication/change
of lattice diagram. No sign is imposed on the bicanonical index. -/
theorem multiplication_lattice_order {K : Type*} [Field K]
    (order : Kˣ →* Multiplicative ℤ)
    (A : Matrix (Fin 3) (Fin 3) K) (B ν plane : Matrix (Fin 6) (Fin 6) K)
    (hA : A.det ≠ 0) (hB : B.det ≠ 0) (hν : ν.det ≠ 0) (hP : plane.det ≠ 0)
    (hdiagram : B*ν = plane*symmetricSquare A) (hplane : order (Units.mk0 plane.det hP) = 1) :
    Multiplicative.toAdd (order (Units.mk0 ν.det hν)) =
      4*Multiplicative.toAdd (order (Units.mk0 A.det hA))-Multiplicative.toAdd (order (Units.mk0 B.det hB)) := by
  have hd := congrArg Matrix.det hdiagram
  rw [Matrix.det_mul,Matrix.det_mul,symmetric_square_det] at hd
  have hdu : Units.mk0 B.det hB*Units.mk0 ν.det hν =
      Units.mk0 plane.det hP*(Units.mk0 A.det hA)^4 := by
    apply Units.ext
    simpa only [Units.val_mul,Units.val_mk0,Units.val_pow_eq_pow_val] using hd
  have ho := congrArg (fun x => Multiplicative.toAdd (order x)) hdu
  simp only [map_mul,map_pow,hplane,one_mul,toAdd_mul,toAdd_pow,nsmul_eq_mul] at ho
  norm_num at ho
  omega

theorem canonical_ring_image (s X Y Z W : R) (h : X*Z = Y^2+s*W) :
    (canonicalMultiplication s).transpose.mulVec ![X^2,X*Y,Y^2,Y*Z,Z^2,W] =
      ![X^2,X*Y,Y^2,Y*Z,Z^2,X*Z] := by
  ext i; fin_cases i <;>
    simp [canonicalMultiplication,Matrix.mulVec,dotProduct,Matrix.transpose_apply,
      Fin.sum_univ_succ,Matrix.cons_val_two,h]
end ArithCoh.Parshin.Horikawa
