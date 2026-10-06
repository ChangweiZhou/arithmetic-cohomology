module
public import Mathlib.Tactic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
@[expose] public section
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.PrymPair

variable {R : Type*} [CommRing R]

def coefficientMatrix (a b : R) (F G : Fin 5 → R) : Matrix (Fin 5) (Fin 5) R :=
  !![a*b,0,0,F 0,G 0; -(a+b),a*b,0,F 1,G 1;
     1,-(a+b),a*b,F 2,G 2; 0,1,-(a+b),F 3,G 3; 0,0,1,F 4,G 4]

def remainder0 (a b : R) (F : Fin 5 → R) : R :=
  F 0-a*b*F 2-a*b*(a+b)*F 3-a*b*((a+b)^2-a*b)*F 4
def remainder1 (a b : R) (F : Fin 5 → R) : R :=
  F 1+(a+b)*F 2+((a+b)^2-a*b)*F 3+((a+b)^3-2*a*b*(a+b))*F 4

theorem universal_remainder_determinant (a b : R) (F G : Fin 5 → R) :
    (coefficientMatrix a b F G).det = remainder0 a b F*remainder1 a b G-
      remainder1 a b F*remainder0 a b G := by
  simp [coefficientMatrix,Matrix.det_succ_row_zero,Matrix.det_fin_one,
    Matrix.submatrix_apply,Fin.sum_univ_succ,Fin.succAbove,Fin.predAbove,
    remainder0,remainder1]
  ring

def cubic (c : Fin 3 → R) (x : R) := c 0+c 1*x+c 2*x^2+x^3
def quartic (a : R) (c : Fin 3 → R) : Fin 5 → R :=
  ![-a*c 0,c 0-a*c 1,c 1-a*c 2,c 2-a,1]

theorem universal_split_determinant (a b : R) (r t : Fin 3 → R) :
    (coefficientMatrix a b (quartic a r) (quartic b t)).det = (b-a)*cubic r b*cubic t a := by
  rw [universal_remainder_determinant]
  simp [quartic,remainder0,remainder1,cubic]
  ring

/-- The index order is five ascending polynomial coefficients, then y. -/
def jointMatrix (a b : R) (F G : Fin 5 → R) : Matrix (Fin 6) (Fin 6) R :=
  !![a*b,0,0,F 0,G 0,0; -(a+b),a*b,0,F 1,G 1,0;
     1,-(a+b),a*b,F 2,G 2,0; 0,1,-(a+b),F 3,G 3,0;
     0,0,1,F 4,G 4,0; 0,0,0,0,0,1]

theorem joint_determinant (a b : R) (F G : Fin 5 → R) :
    (jointMatrix a b F G).det = (coefficientMatrix a b F G).det := by
  have he : (jointMatrix a b F G).submatrix (Fin.succAbove 5) (Fin.succAbove 5)=coefficientMatrix a b F G := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [jointMatrix,coefficientMatrix,Matrix.submatrix_apply,Fin.succAbove,Fin.predAbove]
  rw [Matrix.det_succ_row _ 5,Finset.sum_eq_single 5]
  · change (-1:R)^10*1*((jointMatrix a b F G).submatrix (Fin.succAbove 5) (Fin.succAbove 5)).det=_
    rw [he]; ring
  · intro j hj hne
    have hz : jointMatrix a b F G 5 j=0 := by
      fin_cases j <;> first | rfl | exact False.elim (hne rfl)
    rw [hz,mul_zero,zero_mul]
  · simp

/-- Coefficients of three explicitly labelled linear factors. -/
def rootsCubic (c d e : R) : Fin 3 → R := ![-c*d*e,c*d+c*e+d*e,-(c+d+e)]

theorem cubic_factors (c d e x : R) : cubic (rootsCubic c d e) x=(x-c)*(x-d)*(x-e) := by
  simp [cubic,rootsCubic]; ring

def branchMatrix (a : Fin 8 → R) := jointMatrix (a 0) (a 1)
  (quartic (a 0) (rootsCubic (a 2) (a 3) (a 4)))
  (quartic (a 1) (rootsCubic (a 5) (a 6) (a 7)))

def branchDet (a : Fin 8 → R) : R :=
  (a 1-a 0)*(a 1-a 2)*(a 1-a 3)*(a 1-a 4)*(a 0-a 5)*(a 0-a 6)*(a 0-a 7)

theorem seven_factor_determinant (a : Fin 8 → R) : (branchMatrix a).det = branchDet a := by
  rw [branchMatrix,joint_determinant,universal_split_determinant,cubic_factors,cubic_factors]
  unfold branchDet; ring

theorem integer_witness :
    (branchMatrix (![0,1,2,3,4,5,6,7] : Fin 8 → ℤ)).det=1260 := by
  rw [seven_factor_determinant]; decide

theorem field_nonvanishing {K : Type*} [Field K] (a : Fin 8 → K)
    (h : Function.Injective a) : (branchMatrix a).det ≠ 0 := by
  rw [seven_factor_determinant]
  unfold branchDet
  have hn (i j : Fin 8) (hij : i ≠ j) : a i-a j ≠ 0 := sub_ne_zero.mpr (h.ne hij)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (hn 1 0 (by decide)) (hn 1 2 (by decide))) (hn 1 3 (by decide)))
    (hn 1 4 (by decide))) (hn 0 5 (by decide))) (hn 0 6 (by decide))) (hn 0 7 (by decide))

theorem ring_invertibility (a : Fin 8 → R)
    (h : ∀ i j, i ≠ j → IsUnit (a i-a j)) : IsUnit (branchMatrix a) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  rw [seven_factor_determinant]
  unfold branchDet
  exact ((((((h 1 0 (by decide)).mul (h 1 2 (by decide))).mul
    (h 1 3 (by decide))).mul (h 1 4 (by decide))).mul
    (h 0 5 (by decide))).mul (h 0 6 (by decide))).mul (h 0 7 (by decide))
end ArithCoh.Parshin.PrymPair
