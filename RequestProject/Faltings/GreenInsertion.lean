import Mathlib.Tactic

/-!
# Faltings 1984, Theorem 1: finite divisor-insertion path independence

Page 396 of "Calculus on arithmetic surfaces" reduces the independence
of the determinant-of-cohomology metric under repeated point insertion
to symmetry of the Arakelov Green function G(P,Q).

This file checks the exact finite-divisor combinatorics. The input is a
*finite-valued symmetric Green kernel*, not the actual singular
Arakelov Green function or the Quillen/Faltings norm on cohomology.
No analytic existence or normalization theorem is asserted.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace ArithCoh.Faltings.Arithmetic

variable {P : Type*} [Fintype P] [DecidableEq P]

/-- A finite vector of integral divisor multiplicities. -/
def insertPoint (D : P → ℤ) (p : P) : P → ℤ :=
  fun q => D q + if q = p then 1 else 0

/-- The change in logarithmic metric when inserting p against D. -/
def greenInsertion (G : P → P → ℝ) (D : P → ℤ) (p : P) : ℝ :=
  ∑ q : P, (D q : ℝ) * G p q

/-- Adding one point produces exactly one Green pair contribution. -/
theorem greenInsertion_insertPoint (G : P → P → ℝ) (D : P → ℤ) (p q : P) :
    greenInsertion G (insertPoint D q) p =
      greenInsertion G D p + G p q := by
  unfold greenInsertion insertPoint
  simp only [Int.cast_add, Int.cast_ite, Int.cast_one, Int.cast_zero,
    add_mul, Finset.sum_add_distrib]
  congr 1
  simp

/-- Two point insertions literally commute on the divisor coefficients. -/
theorem insertPoint_comm (D : P → ℤ) (p q : P) :
    insertPoint (insertPoint D p) q =
      insertPoint (insertPoint D q) p := by
  funext x
  simp only [insertPoint]
  ring

/-- The commutator of the two insertion increments is the
antisymmetric part of the Green kernel. -/
theorem insertion_commutator (G : P → P → ℝ) (D : P → ℤ) (p q : P) :
    (greenInsertion G (insertPoint D p) q -
      greenInsertion G D q) -
        (greenInsertion G (insertPoint D q) p -
          greenInsertion G D p) = G q p - G p q := by
  rw [greenInsertion_insertPoint, greenInsertion_insertPoint]
  ring

/-- Faltings 1984, page 396: symmetry of Green's function removes the
order-of-insertion ambiguity, at the level of literal finite sums. -/
theorem insertion_order_independent (G : P → P → ℝ)
    (hG : ∀ p q, G p q = G q p)
    (D : P → ℤ) (p q : P) :
    greenInsertion G (insertPoint D p) q + greenInsertion G D p =
      greenInsertion G (insertPoint D q) p + greenInsertion G D q := by
  rw [greenInsertion_insertPoint, greenInsertion_insertPoint, hG p q]
  ring

/-- Applying two insertions in either order has identical total log
metric increment. -/
theorem two_point_metric_increment (G : P → P → ℝ)
    (hG : ∀ p q, G p q = G q p) (D : P → ℤ) (p q : P) :
    greenInsertion G D p + greenInsertion G (insertPoint D p) q =
      greenInsertion G D q + greenInsertion G (insertPoint D q) p := by
  rw [greenInsertion_insertPoint, greenInsertion_insertPoint, hG p q]
  ring

end ArithCoh.Faltings.Arithmetic
