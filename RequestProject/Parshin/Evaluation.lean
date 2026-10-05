module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# Primitive evaluation matrices

These are actual determinant calculations over an arbitrary field. They precede
the Frey specializations: the two- and three-dimensional hyperelliptic
Vandermonde regressions of the first paper, and the linear-algebra obstruction
to choosing several points in a single fibre.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace ArithCoh.Parshin

open Matrix

def hyperellipticTwo {K : Type*} [Field K] (x y : Fin 2 → K) : Matrix (Fin 2) (Fin 2) K :=
  !![1 / y 0, x 0 / y 0; 1 / y 1, x 1 / y 1]

theorem hyperellipticTwo_det {K : Type*} [Field K] (x y : Fin 2 → K)
    (hy : ∀ i, y i ≠ 0) :
    (hyperellipticTwo x y).det = (x 1 - x 0) / (y 0 * y 1) := by
  simp only [hyperellipticTwo, Matrix.det_fin_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  field_simp [hy 0, hy 1]

def hyperellipticThree {K : Type*} [Field K] (x y : Fin 3 → K) : Matrix (Fin 3) (Fin 3) K :=
  !![1 / y 0, x 0 / y 0, (x 0) ^ 2 / y 0;
     1 / y 1, x 1 / y 1, (x 1) ^ 2 / y 1;
     1 / y 2, x 2 / y 2, (x 2) ^ 2 / y 2]

theorem hyperellipticThree_det {K : Type*} [Field K] (x y : Fin 3 → K)
    (hy : ∀ i, y i ≠ 0) :
    (hyperellipticThree x y).det =
      ((x 1 - x 0) * (x 2 - x 0) * (x 2 - x 1)) / (y 0 * y 1 * y 2) := by
  simp only [hyperellipticThree, Matrix.det_fin_three, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  field_simp [hy 0, hy 1, hy 2]
  ring

theorem hyperellipticThree_det_ne_zero {K : Type*} [Field K] (x y : Fin 3 → K)
    (hy : ∀ i, y i ≠ 0) (h10 : x 1 ≠ x 0) (h20 : x 2 ≠ x 0) (h21 : x 2 ≠ x 1) :
    (hyperellipticThree x y).det ≠ 0 := by
  rw [hyperellipticThree_det x y hy]
  exact div_ne_zero
    (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h10) (sub_ne_zero.mpr h20))
      (sub_ne_zero.mpr h21))
    (mul_ne_zero (mul_ne_zero (hy 0) (hy 1)) (hy 2))

/-- The same determinant in arbitrary genus. -/
def hyperellipticEvaluation {K : Type*} [Field K] {g : ℕ}
    (x y : Fin g → K) : Matrix (Fin g) (Fin g) K :=
  Matrix.of (fun i j => (x i)^j.val/y i)

theorem hyperellipticEvaluation_det {K : Type*} [Field K] {g : ℕ}
    (x y : Fin g → K) :
    (hyperellipticEvaluation x y).det =
      (∏ i : Fin g, ∏ j ∈ Finset.Ioi i, (x j-x i))/(∏ i, y i) := by
  have heq : hyperellipticEvaluation x y =
      Matrix.of (fun i j => (y i)⁻¹ * Matrix.vandermonde x i j) := by
    ext i j
    simp [hyperellipticEvaluation, Matrix.vandermonde, div_eq_mul_inv, mul_comm]
  rw [heq, Matrix.det_mul_column, Matrix.det_vandermonde]
  simp [div_eq_mul_inv, mul_comm]

theorem hyperellipticEvaluation_full_rank {K : Type*} [Field K] {g : ℕ}
    (x y : Fin g → K) (hx : Function.Injective x) (hy : ∀ i, y i ≠ 0) :
    (hyperellipticEvaluation x y).det ≠ 0 := by
  have hv := Matrix.det_vandermonde_ne_zero_iff.mpr hx
  rw [hyperellipticEvaluation_det, ← Matrix.det_vandermonde]
  exact div_ne_zero hv (Finset.prod_ne_zero_iff.mpr (fun i _ => hy i))

/-- Local valuation cancellation in the first paper, with the valuation of the
displayed determinant supplied explicitly. -/
theorem local_vandermonde_cancellation {dx y differences det : ℤ}
    (hv : det = differences + dx - y) : dx - det = y - differences := by linarith

end ArithCoh.Parshin
