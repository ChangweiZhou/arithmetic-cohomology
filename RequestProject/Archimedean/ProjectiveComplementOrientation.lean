module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! The exact sign introduced by deleting different denominator coordinates
from a homogeneous-coordinate permutation. The determinant is derived from
Laplace expansion of the actual permutation matrix. -/

@[expose] public noncomputable section

open Matrix Equiv

namespace ArithCoh.Projective

variable (R : Type*) [CommRing R] (N : ℕ)

 def projectiveComplementPermutationMatrix (σ : Equiv.Perm (Fin (N + 1)))
    (i j : Fin (N + 1)) : Matrix (Fin N) (Fin N) R :=
  (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) R).submatrix
    (fun a => σ (j.succAbove a)) i.succAbove

 theorem projectiveComplementPermutationMatrix_det
    (σ : Equiv.Perm (Fin (N + 1))) (i j : Fin (N + 1)) (h : σ j = i) :
    (projectiveComplementPermutationMatrix R N σ i j).det =
      (-1 : R) ^ (j.val + i.val) * (Equiv.Perm.sign σ : R) := by
  classical
  let P : Matrix (Fin (N + 1)) (Fin (N + 1)) R :=
    (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) R).submatrix σ id
  have hrow (k : Fin (N + 1)) : P j k = if k = i then 1 else 0 := by
    simp [P, Matrix.one_apply, h, eq_comm]
  have hLap := Matrix.det_succ_row P j
  simp only [hrow, mul_ite, mul_one, mul_zero, ite_mul, zero_mul] at hLap
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true] at hLap
  change P.det = (-1 : R) ^ (j.val + i.val) *
    (projectiveComplementPermutationMatrix R N σ i j).det at hLap
  have hP : P.det = (Equiv.Perm.sign σ : R) := by
    simp [P, Matrix.det_permute]
  have hs : (-1 : R) ^ (j.val + i.val) * (-1 : R) ^ (j.val + i.val) = 1 := by
    rw [← mul_pow]
    simp
  calc
    (projectiveComplementPermutationMatrix R N σ i j).det =
        ((-1 : R) ^ (j.val + i.val) * (-1 : R) ^ (j.val + i.val)) *
          (projectiveComplementPermutationMatrix R N σ i j).det := by rw [hs, one_mul]
    _ = (-1 : R) ^ (j.val + i.val) * P.det := by rw [mul_assoc, ← hLap]
    _ = _ := by rw [hP]

/-- Exchanging the old and new denominator gives precisely this orientation
factor on their naturally ordered complementary coordinate lists. -/
 theorem projectiveComplementSwapMatrix_det
    (i j : Fin (N + 1)) (hji : j ≠ i) :
    (projectiveComplementPermutationMatrix R N (Equiv.swap j i) i j).det =
      (-1 : R) ^ (i.val + j.val + 1) := by
  rw [projectiveComplementPermutationMatrix_det R N (Equiv.swap j i) i j
    (Equiv.swap_apply_left j i)]
  simp [Equiv.Perm.sign_swap hji, pow_succ, add_comm]

end ArithCoh.Projective
