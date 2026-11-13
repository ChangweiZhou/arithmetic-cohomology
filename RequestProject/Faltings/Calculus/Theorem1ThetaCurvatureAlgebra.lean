import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Faltings 1984, Theorem 1, printed p.397: theta curvature cancellation

This file formalizes the nontrivial algebra in the final paragraph of
Faltings's proof of Theorem 1. On the r-fold product X^r, the curvature
computed from the Green point-insertion metric is reorganized into
the pullback of the translation-invariant theta curvature.

The actual differential-geometric INPUT of this computation consists of
the Green kernel's two-point ddbar formula and the equality
deg(E)=r+g-1. Those are NOT asserted or constructed here.

The curvature cancellation itself does NOT assume the desired equality
with the theta form. Its matrix form is, for n=r=card I,

  [ (r+g-1)/g + (r-1)(g-1)/g ] sum_k a_k b_k
      - (1/2) sum_(k,l) (a_k-a_l)(b_k-b_l)
    = (sum_k a_k)(sum_l b_l).

The sum of pair differences is over ALL ordered pairs: its diagonal
terms are identically zero. The coefficient (r-1)(g-1)/g is exactly
what remains after summing the printed off-diagonal Green correction.

The proof is polymorphic over any characteristic-zero field F,\nso it applies to the complex-valued coefficients of (1,1)-forms\nafter the genuine wedge/pullback operations have been constructed.\n\nThis is an isolated SOURCE CALCULATION, not the full geometric
determinant metric, theta descent, or Theorem 1(iii) isometry.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace ArithCoh.Faltings.Calculus

variable {F : Type*} [Field F] [CharZero F]

private theorem double_sum_const_left
    {I : Type*} [Fintype I] (a : I → F) :
    (∑ i : I, ∑ _j : I, a i) =
      (Fintype.card I : F) * (∑ i : I, a i) := by
  calc
    (∑ i : I, ∑ _j : I, a i) =
        ∑ i : I, (Fintype.card I : F) * a i := by
      apply Finset.sum_congr rfl
      intro i _
      simp [Finset.sum_const, nsmul_eq_mul]
    _ = (Fintype.card I : F) * (∑ i : I, a i) := by
      rw [Finset.mul_sum]

private theorem double_sum_prod
    {I : Type*} [Fintype I] (a b : I → F) :
    (∑ i : I, ∑ j : I, a i * b j) =
      (∑ i : I, a i) * (∑ j : I, b j) := by
  calc
    (∑ i : I, ∑ j : I, a i * b j) =
        ∑ i : I, a i * (∑ j : I, b j) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
    _ = (∑ i : I, a i) * (∑ j : I, b j) := by
      rw [Finset.sum_mul]

/-- The exact off-diagonal pair-difference identity on p.397.
This is the polarised form of the familiar variance identity.
It is proved using finite double sums, not a theta-curvature premise. -/
theorem greenTheta_pairDifference_doubleSum
    {I : Type*} [Fintype I] (a b : I → F) :
    (∑ i : I, ∑ j : I, (a i - a j) * (b i - b j)) =
      2 * (Fintype.card I : F) * (∑ i : I, a i * b i) -
        2 * (∑ i : I, a i) * (∑ j : I, b j) := by
  have hDiagonal := double_sum_const_left (fun i : I => a i * b i)
  have hDiagonalSwap :
      (∑ i : I, ∑ j : I, a j * b j) =
        (Fintype.card I : F) * (∑ j : I, a j * b j) := by
    rw [Finset.sum_comm]
    exact double_sum_const_left (fun j : I => a j * b j)
  have hCross := double_sum_prod a b
  have hCrossSwap :
      (∑ i : I, ∑ j : I, a j * b i) =
        (∑ i : I, a i) * (∑ j : I, b j) := by
    rw [Finset.sum_comm]
    calc
      (∑ j : I, ∑ i : I, a j * b i) =
          (∑ j : I, a j) * (∑ i : I, b i) :=
        double_sum_prod a b
      _ = _ := rfl
  calc
    (∑ i : I, ∑ j : I, (a i - a j) * (b i - b j)) =
        (∑ i : I, ∑ j : I, a i * b i) +
        (∑ i : I, ∑ j : I, a j * b j) -
        (∑ i : I, ∑ j : I, a i * b j) -
        (∑ i : I, ∑ j : I, a j * b i) := by
      have hex (i j : I) :
          (a i - a j) * (b i - b j) =
            a i * b i + a j * b j -
              a i * b j - a j * b i := by ring
      simp_rw [hex, Finset.sum_sub_distrib, Finset.sum_add_distrib] <;> ring
    _ = 2 * (Fintype.card I : F) * (∑ i : I, a i * b i) -
          2 * (∑ i : I, a i) * (∑ j : I, b j) := by
      rw [hDiagonal, hDiagonalSwap, hCross, hCrossSwap]
      ring

/-- The coefficient simplification in Faltings's printed p.397:
the canonical degree r+g-1 and the Green diagonal correction
(r-1)(g-1) add to rg, for any g != 0. -/
theorem greenTheta_diagonal_coefficient
    (r g : F) (hg : g ≠ 0) :
    (r + g - 1) / g + (r - 1) * (g - 1) / g = r := by
  field_simp [hg]
  ring

/-- The final numerical theta-curvature identity on p.397.
After the original Green ddbar identity is applied, the Chern
curvature in EVERY pair of holomorphic/antiholomorphic coefficients
collapses to the rank-one pullback
(sum_k a_k) * (sum_l b_l).

No assumed insertion isometry or theta curvature equality appears
among the hypotheses. Only the genus denominator g != 0 remains. -/
theorem theorem1_theta_curvature_algebra
    {I : Type*} [Fintype I]
    (g : F) (hg : g ≠ 0) (a b : I → F) :
    (((Fintype.card I : F) + g - 1) / g +
       ((Fintype.card I : F) - 1) * (g - 1) / g) *
        (∑ i : I, a i * b i) -
      (1 / 2 : F) *
        (∑ i : I, ∑ j : I, (a i - a j) * (b i - b j)) =
      (∑ i : I, a i) * (∑ j : I, b j) := by
  rw [greenTheta_diagonal_coefficient _ g hg,
    greenTheta_pairDifference_doubleSum a b]
  ring

end ArithCoh.Faltings.Calculus
