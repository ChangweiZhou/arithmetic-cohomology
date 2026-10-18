import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace ArithCoh.Parshin.CompactPlucker
variable {R : Type*} [CommRing R]

def canonicalMinor (z0 z1 w : R) : Matrix (Fin 3) (Fin 3) R :=
  !![1,0,z0;1,0,z1;1,1,w]
def quadraticMinor (r z0 z1 z2 w0 w1 v : R) : Matrix (Fin 6) (Fin 6) R :=
  !![1,0,0,z0,0,z0^2;1,0,0,z1,0,z1^2;1,0,0,z2,0,z2^2;
     1,1,1,w0,w0,w0^2;1,1,1,w1,w1,w1^2;1,r,r^2,v,r*v,v^2]

lemma canonical_determinant (z0 z1 w : R) : (canonicalMinor z0 z1 w).det=z0-z1 := by
  simp [canonicalMinor,Matrix.det_fin_three]
  ring

/-- Exact six-row identity over any commutative ring, independent of the final root v. -/
theorem quadratic_determinant (r z0 z1 z2 w0 w1 v : R) :
    (quadraticMinor r z0 z1 z2 w0 w1 v).det=
      r*(r-1)*(w0-w1)*(z0-z1)*(z0-z2)*(z1-z2) := by
  simp [quadraticMinor,Matrix.det_succ_row_zero (n := 5),
    Matrix.det_succ_row_zero (n := 4),Matrix.det_succ_row_zero (n := 3),
    Fin.succAbove,Matrix.det_fin_three,Finset.sum_fin_eq_sum_range,Finset.sum_range_succ]
  ring

lemma quadratic_determinant_eisenstein (r z0 z1 z2 w0 w1 v : R)
    (hr : r^2-r+1=0) :
    (quadraticMinor r z0 z1 z2 w0 w1 v).det=
      -(w0-w1)*(z0-z1)*(z0-z2)*(z1-z2) := by
  have h : r*(r-1)=-1 := by linear_combination hr
  rw [quadratic_determinant,h]
  ring

theorem quadratic_minor_nonzero {K : Type*} [Field K]
    (r z0 z1 z2 w0 w1 v : K) (hr : r^2-r+1=0)
    (hz01 : z0 ≠ z1) (hz02 : z0 ≠ z2) (hz12 : z1 ≠ z2) (hw : w0 ≠ w1) :
    (quadraticMinor r z0 z1 z2 w0 w1 v).det ≠ 0 := by
  rw [quadratic_determinant_eisenstein _ _ _ _ _ _ _ hr]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr hw))
    (sub_ne_zero.mpr hz01)) (sub_ne_zero.mpr hz02)) (sub_ne_zero.mpr hz12)

/-- Row normalization preserves the certificate; denominators are genuine units. -/
theorem normalized_minor_nonzero {K : Type*} [Field K] {r : ℕ}
    (M : Matrix (Fin r) (Fin r) K) (d : Fin r→K) (hd : ∀ i, d i ≠ 0)
    (hM : M.det ≠ 0) :
    (Matrix.diagonal (fun i => (d i)⁻¹)*M).det ≠ 0 := by
  rw [Matrix.det_mul,Matrix.det_diagonal]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _ => inv_ne_zero (hd i))) hM
end ArithCoh.Parshin.CompactPlucker
