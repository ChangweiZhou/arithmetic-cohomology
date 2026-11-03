module
public import RequestProject.Parshin.AbelJacobiYuanDGH.Pairing
public import Mathlib.Data.Matrix.Mul
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.AbelJacobiYuanDGH
open scoped BigOperators

variable {V B : Type*} [AddCommGroup V] [Module ℚ V]
  [AddCommGroup B] [Module ℚ B]

def gram {I : Type*} (p : Pairing (V := V) (B := B)) (s : I → V) :
    Matrix I I B := fun i j => -p (s i) (s j)

theorem coordinate_change {I J : Type*} [Fintype I]
    (p : Pairing (V := V) (B := B)) (s : I → V) (T : Matrix J I ℚ) (i j : J) :
    gram p (fun k => ∑ a, T k a • s a) i j =
      ∑ a, ∑ b, (T i a*T j b) • gram p s a b := by
  simp only [gram, finite_pairing_expansion, smul_neg, Finset.sum_neg_distrib]

/-- Literal T G T^t identity after evaluating the class pairing into Q. -/
theorem gram_matrix_transformation {I J : Type*} [Fintype I]
    (p : Pairing (V := V) (B := ℚ)) (s : I → V) (T : Matrix J I ℚ) :
    gram p (fun k => ∑ a, T k a • s a) = T * gram p s * T.transpose := by
  ext i j
  rw [coordinate_change]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, smul_eq_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem three_point_pairing (p : Pairing (V := V) (B := B))
    (s0 s1 s2 : V) (W0 D01 D02 D12 : B)
    (h00 : p s0 s0 = -W0) (h10 : p s1 s0 = D01)
    (h02 : p s0 s2 = D02) (h12 : p s1 s2 = D12) :
    -p (s1-s0) (s2-s0) = W0+D01+D02-D12 := by
  simp only [map_sub, LinearMap.sub_apply]
  rw [h00, h10, h02, h12]
  abel

omit [Module ℚ V] in
theorem basepoint_change (s0 s1 s2 : V) :
    s0-s1 = -(s1-s0) ∧ s2-s1 = (s2-s0)-(s1-s0) := by
  constructor <;> abel

theorem basepoint_second_diagonal (p : Pairing (V := V) (B := B))
    (hsym : ∀ x y, p x y = p y x) (u v : V) :
    -p (v-u) (v-u) = -p v v+(-p u u)-(2:ℚ) • (-p u v) := by
  have h := square_sub p 1 v u
  simp only [one_smul, one_pow] at h
  rw [h, hsym v u]
  module

theorem basepoint_line_identity (W0 W1 W2 D01 D02 D12 : B) :
    (W0+W2+(2:ℚ) • D02)+(W0+W1+(2:ℚ) • D01)-
      (2:ℚ) • (W0+D01+D02-D12) = W1+W2+(2:ℚ) • D12 := by module

theorem basepoint_integer_matrix :
    (!![-1,0;-1,1] : Matrix (Fin 2) (Fin 2) ℤ).det = -1 := by
  norm_num [Matrix.det_fin_two]

end ArithCoh.Parshin.AbelJacobiYuanDGH
