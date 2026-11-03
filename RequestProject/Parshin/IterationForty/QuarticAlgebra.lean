import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic

/-! Actual quartic polynomial and Sylvester-determinant discriminant. -/
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.IterationForty
open Polynomial
variable {R : Type*} [CommRing R] [Nontrivial R]

def quartic (a b c : R) : R[X] := X ^ 4 + C a * X ^ 2 + C b * X + C c

def quarticDiscriminant (a b c : R) : R :=
  256 * c ^ 3 - 128 * a ^ 2 * c ^ 2 + 144 * a * b ^ 2 * c +
    16 * a ^ 4 * c - 4 * a ^ 3 * b ^ 2 - 27 * b ^ 4

lemma quartic_natDegree (a b c : R) : (quartic a b c).natDegree = 4 := by
  unfold quartic
  compute_degree!

lemma quartic_monic (a b c : R) : (quartic a b c).Monic := by
  unfold quartic
  monicity!

def discriminantMatrix (a b c : R) : Matrix (Fin 7) (Fin 7) R :=
  !![c,0,0,b,0,0,0;
    b,c,0,2*a,b,0,0;
    a,b,c,0,2*a,b,0;
    0,a,b,4,0,2*a,b;
    1,0,a,0,4,0,2*a;
    0,1,0,0,0,4,0;
    0,0,1,0,0,0,4]

def quarticSylvester (a b c : R) : Matrix (Fin 7) (Fin 7) R :=
  (quartic a b c).sylvesterDeriv.reindex
    (finCongr (by simp [quartic_natDegree])) (finCongr (by simp [quartic_natDegree]))

lemma sylvesterDeriv_degree_four {f : R[X]} (hf : f.natDegree = 4) :
    f.sylvesterDeriv.reindex (finCongr (by rw [hf])) (finCongr (by rw [hf])) =
    !![f.coeff 0,0,0,f.coeff 1,0,0,0;
       f.coeff 1,f.coeff 0,0,2*f.coeff 2,f.coeff 1,0,0;
       f.coeff 2,f.coeff 1,f.coeff 0,3*f.coeff 3,2*f.coeff 2,f.coeff 1,0;
       f.coeff 3,f.coeff 2,f.coeff 1,4*f.coeff 4,3*f.coeff 3,2*f.coeff 2,f.coeff 1;
       f.coeff 4,f.coeff 3,f.coeff 2,0,4*f.coeff 4,3*f.coeff 3,2*f.coeff 2;
       0,f.coeff 4,f.coeff 3,0,0,4*f.coeff 4,3*f.coeff 3;
       0,0,1,0,0,0,4] := by
  ext ⟨i,hi⟩ ⟨j,hj⟩
  simp only [sylvesterDeriv, hf, OfNat.ofNat_ne_zero, ↓reduceDIte, sylvester, Fin.addCases,
    Nat.add_one_sub_one, Fin.val_castLT, Set.mem_Icc, Fin.val_fin_le, Fin.val_subNat, Fin.val_cast,
    tsub_le_iff_right, coeff_derivative, eq_rec_constant, dite_eq_ite, Nat.reduceMul, Nat.reduceSub,
    Nat.cast_ofNat, Matrix.reindex_apply, finCongr_symm, Matrix.submatrix_apply, finCongr_apply,
    Fin.cast_mk, Matrix.updateRow_apply, Fin.mk.injEq, Matrix.of_apply, Fin.mk_le_mk, one_mul,
    Matrix.cons_val', Matrix.cons_val_fin_one]
  have hi' : i ∈ Finset.range 7 := Finset.mem_range.mpr hi
  have hj' : j ∈ Finset.range 7 := Finset.mem_range.mpr hj
  fin_cases hi' <;>
  · simp only [and_true, Fin.isValue, Fin.mk_one, Fin.reduceFinMk, Fin.zero_eta,
      le_add_iff_nonneg_left, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val,
      mul_one, Nat.cast_zero, Nat.reduceAdd, Nat.reduceEqDiff, Nat.reduceLeDiff, nonpos_iff_eq_zero,
      OfNat.one_ne_ofNat, OfNat.zero_ne_ofNat, ↓reduceIte, zero_add, zero_le, zero_tsub]
    fin_cases hj' <;> norm_num <;> ring

lemma quartic_sylvester (a b c : R) :
    quarticSylvester a b c = discriminantMatrix a b c := by
  unfold quarticSylvester
  rw [sylvesterDeriv_degree_four (quartic_natDegree a b c)]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [quartic, discriminantMatrix]

def minor6_0 (a b c : R) : Matrix (Fin 6) (Fin 6) R :=
  !![c,0,2*a,b,0,0;
    b,c,0,2*a,b,0;
    a,b,4,0,2*a,b;
    0,a,0,4,0,2*a;
    1,0,0,0,4,0;
    0,1,0,0,0,4]

lemma minor6_0_eq (a b c : R) :
    (discriminantMatrix a b c).submatrix Fin.succ (Fin.succAbove 0) = minor6_0 a b c := by
  ext i k
  fin_cases i <;> fin_cases k <;> rfl

def minor5_0_0 (a b c : R) : Matrix (Fin 5) (Fin 5) R :=
  !![c,0,2*a,b,0;
    b,4,0,2*a,b;
    a,0,4,0,2*a;
    0,0,0,4,0;
    1,0,0,0,4]

lemma minor5_0_0_eq (a b c : R) :
    (minor6_0 a b c).submatrix Fin.succ (Fin.succAbove 0) = minor5_0_0 a b c := by
  ext i l
  fin_cases i <;> fin_cases l <;> rfl

lemma minor5_0_0_det (a b c : R) :
    (minor5_0_0 a b c).det = 256 * c + (-64) * a ^ 2 := by
  simp [minor5_0_0, Matrix.det_succ_row_zero (n := 4),
    Matrix.det_succ_row_zero (n := 3), Fin.succAbove, Matrix.det_fin_three,
    Finset.sum_fin_eq_sum_range, Finset.sum_range_succ]
  ring

def minor5_0_2 (a b c : R) : Matrix (Fin 5) (Fin 5) R :=
  !![b,c,2*a,b,0;
    a,b,0,2*a,b;
    0,a,4,0,2*a;
    1,0,0,4,0;
    0,1,0,0,4]

lemma minor5_0_2_eq (a b c : R) :
    (minor6_0 a b c).submatrix Fin.succ (Fin.succAbove (Fin.succ (1 : Fin 5))) = minor5_0_2 a b c := by
  ext i l
  fin_cases i <;> fin_cases l <;> rfl

lemma minor5_0_2_det (a b c : R) :
    (minor5_0_2 a b c).det = 36 * b ^ 2 + (-32) * a * c + 8 * a ^ 3 := by
  simp [minor5_0_2, Matrix.det_succ_row_zero (n := 4),
    Matrix.det_succ_row_zero (n := 3), Fin.succAbove, Matrix.det_fin_three,
    Finset.sum_fin_eq_sum_range, Finset.sum_range_succ]
  ring

def minor5_0_3 (a b c : R) : Matrix (Fin 5) (Fin 5) R :=
  !![b,c,0,b,0;
    a,b,4,2*a,b;
    0,a,0,0,2*a;
    1,0,0,4,0;
    0,1,0,0,4]

lemma minor5_0_3_eq (a b c : R) :
    (minor6_0 a b c).submatrix Fin.succ (Fin.succAbove (Fin.succ (Fin.succ (1 : Fin 4)))) = minor5_0_3 a b c := by
  ext i l
  fin_cases i <;> fin_cases l <;> rfl

lemma minor5_0_3_det (a b c : R) :
    (minor5_0_3 a b c).det = (-24) * a * b := by
  simp [minor5_0_3, Matrix.det_succ_row_zero (n := 4),
    Matrix.det_succ_row_zero (n := 3), Fin.succAbove, Matrix.det_fin_three,
    Finset.sum_fin_eq_sum_range, Finset.sum_range_succ]
  ring

lemma minor6_0_det (a b c : R) :
    (minor6_0 a b c).det = 256 * c ^ 2 + 96 * a * b ^ 2 + (-128) * a ^ 2 * c + 16 * a ^ 4 := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
    Fin.succ_zero_eq_one, pow_zero, pow_one, add_zero]
  rw [minor5_0_0_eq, minor5_0_0_det]
  rw [minor5_0_2_eq, minor5_0_2_det]
  rw [minor5_0_3_eq, minor5_0_3_det]
  have hr : minor6_0 a b c 0 = ![c,0,2*a,b,0,0] := rfl
  simp only [hr, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_one, zero_mul, one_mul,
    mul_zero, mul_one, zero_add, add_zero]
  norm_num
  ring

def minor6_3 (a b c : R) : Matrix (Fin 6) (Fin 6) R :=
  !![b,c,0,b,0,0;
    a,b,c,2*a,b,0;
    0,a,b,0,2*a,b;
    1,0,a,4,0,2*a;
    0,1,0,0,4,0;
    0,0,1,0,0,4]

lemma minor6_3_eq (a b c : R) :
    (discriminantMatrix a b c).submatrix Fin.succ (Fin.succAbove (Fin.succ (Fin.succ (1 : Fin 5)))) = minor6_3 a b c := by
  ext i k
  fin_cases i <;> fin_cases k <;> rfl

def minor5_3_0 (a b c : R) : Matrix (Fin 5) (Fin 5) R :=
  !![b,c,2*a,b,0;
    a,b,0,2*a,b;
    0,a,4,0,2*a;
    1,0,0,4,0;
    0,1,0,0,4]

lemma minor5_3_0_eq (a b c : R) :
    (minor6_3 a b c).submatrix Fin.succ (Fin.succAbove 0) = minor5_3_0 a b c := by
  ext i l
  fin_cases i <;> fin_cases l <;> rfl

lemma minor5_3_0_det (a b c : R) :
    (minor5_3_0 a b c).det = 36 * b ^ 2 + (-32) * a * c + 8 * a ^ 3 := by
  simp [minor5_3_0, Matrix.det_succ_row_zero (n := 4),
    Matrix.det_succ_row_zero (n := 3), Fin.succAbove, Matrix.det_fin_three,
    Finset.sum_fin_eq_sum_range, Finset.sum_range_succ]
  ring

def minor5_3_1 (a b c : R) : Matrix (Fin 5) (Fin 5) R :=
  !![a,c,2*a,b,0;
    0,b,0,2*a,b;
    1,a,4,0,2*a;
    0,0,0,4,0;
    0,1,0,0,4]

lemma minor5_3_1_eq (a b c : R) :
    (minor6_3 a b c).submatrix Fin.succ (Fin.succAbove 1) = minor5_3_1 a b c := by
  ext i l
  fin_cases i <;> fin_cases l <;> rfl

lemma minor5_3_1_det (a b c : R) :
    (minor5_3_1 a b c).det = 24 * a * b := by
  simp [minor5_3_1, Matrix.det_succ_row_zero (n := 4),
    Matrix.det_succ_row_zero (n := 3), Fin.succAbove, Matrix.det_fin_three,
    Finset.sum_fin_eq_sum_range, Finset.sum_range_succ]
  ring

def minor5_3_3 (a b c : R) : Matrix (Fin 5) (Fin 5) R :=
  !![a,b,c,b,0;
    0,a,b,2*a,b;
    1,0,a,0,2*a;
    0,1,0,4,0;
    0,0,1,0,4]

lemma minor5_3_3_eq (a b c : R) :
    (minor6_3 a b c).submatrix Fin.succ (Fin.succAbove (Fin.succ (Fin.succ (1 : Fin 4)))) = minor5_3_3 a b c := by
  ext i l
  fin_cases i <;> fin_cases l <;> rfl

lemma minor5_3_3_det (a b c : R) :
    (minor5_3_3 a b c).det = 9 * b ^ 2 + (-8) * a * c + 4 * a ^ 3 := by
  simp [minor5_3_3, Matrix.det_succ_row_zero (n := 4),
    Matrix.det_succ_row_zero (n := 3), Fin.succAbove, Matrix.det_fin_three,
    Finset.sum_fin_eq_sum_range, Finset.sum_range_succ]
  ring

lemma minor6_3_det (a b c : R) :
    (minor6_3 a b c).det = 27 * b ^ 3 + (-48) * a * b * c + 4 * a ^ 3 * b := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
    Fin.succ_zero_eq_one, pow_zero, pow_one, add_zero]
  rw [minor5_3_0_eq, minor5_3_0_det]
  rw [minor5_3_1_eq, minor5_3_1_det]
  rw [minor5_3_3_eq, minor5_3_3_det]
  have hr : minor6_3 a b c 0 = ![b,c,0,b,0,0] := rfl
  simp only [hr, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_one, zero_mul, one_mul,
    mul_zero, mul_one, zero_add, add_zero]
  norm_num
  ring

lemma quartic_matrix_det (a b c : R) :
    (discriminantMatrix a b c).det = quarticDiscriminant a b c := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
    Fin.succ_zero_eq_one, pow_zero, pow_one, add_zero]
  rw [minor6_0_eq, minor6_0_det, minor6_3_eq, minor6_3_det]
  have hr : discriminantMatrix a b c 0 = ![c,0,0,b,0,0,0] := rfl
  simp only [hr, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_one, zero_mul, one_mul,
    mul_zero, mul_one, zero_add, add_zero]
  unfold quarticDiscriminant
  norm_num
  ring

theorem quartic_discriminant (a b c : R) :
    (quartic a b c).discr = quarticDiscriminant a b c := by
  let e : Fin ((quartic a b c).natDegree - 1 + (quartic a b c).natDegree) ≃ Fin 7 :=
    finCongr (by simp [quartic_natDegree])
  rw [discr, ← Matrix.det_reindex_self e]
  change (quarticSylvester a b c).det * (-1) ^ ((quartic a b c).natDegree *
    ((quartic a b c).natDegree - 1) / 2) = _
  rw [quartic_sylvester, quartic_matrix_det, quartic_natDegree]
  norm_num

theorem discriminant_weighted_scaling (a b c u : R) :
    quarticDiscriminant (u ^ 2 * a) (u ^ 3 * b) (u ^ 4 * c) =
      u ^ 12 * quarticDiscriminant a b c := by
  unfold quarticDiscriminant
  ring

theorem pencil_discriminant (t : R) : (quartic 0 1 t).discr = 256 * t ^ 3 - 27 := by
  rw [quartic_discriminant]
  norm_num [quarticDiscriminant]

theorem triple_root_factorization (r : R) :
    quartic (-6 * r ^ 2) (8 * r ^ 3) (-3 * r ^ 4) =
      (X - C r) ^ 3 * (X + C (3 * r)) := by
  unfold quartic
  simp only [map_mul, map_pow, map_neg, map_ofNat]
  ring

end ArithCoh.Parshin.IterationForty
