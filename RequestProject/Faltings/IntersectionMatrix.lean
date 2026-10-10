import Mathlib.Tactic

/-!
# Faltings 1984, Theorem 4(a): intersection matrices of reducible fibres

Instead of defining a vertical form to be the negative Dirichlet energy,
start from the actual numerical properties used on pp. 408-409:

  * a symmetric matrix of component intersections,
  * total fibre perpendicular to each component (zero row sum),
  * nonnegative off-diagonal intersections.

The negative square identity is derived from these three assumptions.
This is independent of the explicit edge-incidence model, and applies to
any symmetric real matrix satisfying the hypotheses. Connecting a
particular arithmetic fibre's geometric intersection numbers to this
numerical matrix remains a separate geometric input.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace ArithCoh.Faltings.Arithmetic

variable {V : Type*} [Fintype V]

/-- Intersection pairing of component coefficient vectors. -/
def componentIntersection (M : V → V → ℝ) (u v : V → ℝ) : ℝ :=
  ∑ i : V, ∑ j : V, u i * M i j * v j

private theorem row_square_zero (M : V → V → ℝ) (u : V → ℝ)
    (hRow : ∀ i, ∑ j : V, M i j = 0) :
    (∑ i : V, ∑ j : V, M i j * (u i)^2) = 0 := by
  calc
    _ = ∑ i : V, (∑ j : V, M i j) * (u i)^2 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_mul]
    _ = 0 := by simp [hRow]

private theorem col_square_zero (M : V → V → ℝ) (u : V → ℝ)
    (hSym : ∀ i j, M i j = M j i)
    (hRow : ∀ i, ∑ j : V, M i j = 0) :
    (∑ i : V, ∑ j : V, M i j * (u j)^2) = 0 := by
  calc
    _ = ∑ j : V, ∑ i : V, M i j * (u j)^2 := Finset.sum_comm
    _ = ∑ j : V, ∑ i : V, M j i * (u j)^2 := by
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      rw [hSym i j]
    _ = ∑ j : V, (∑ i : V, M j i) * (u j)^2 := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_mul]
    _ = 0 := by simp [hRow]

/-- Faltings's component intersection identity:
  (u,u) = -1/2 * sum_ij M_ij (u_i-u_j)^2.
Crucially the right-hand side follows from symmetry and fibre
orthogonality, rather than being the definition of (u,u). -/
theorem componentIntersection_eq_neg_difference
    (M : V → V → ℝ) (u : V → ℝ)
    (hSym : ∀ i j, M i j = M j i)
    (hRow : ∀ i, ∑ j : V, M i j = 0) :
    componentIntersection M u u =
      -(1 / 2 : ℝ) * (∑ i : V, ∑ j : V,
        M i j * (u i - u j) ^ 2) := by
  have hExpand :
      (∑ i : V, ∑ j : V, M i j * (u i - u j)^2) =
      (∑ i : V, ∑ j : V, M i j * (u i)^2) -
        2 * (∑ i : V, ∑ j : V, u i * M i j * u j) +
        (∑ i : V, ∑ j : V, M i j * (u j)^2) := by
    calc
      _ = ∑ i : V, ∑ j : V,
        (M i j * (u i)^2 - 2 * (u i * M i j * u j) +
          M i j * (u j)^2) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum]
        ring
  rw [row_square_zero M u hRow, col_square_zero M u hSym hRow] at hExpand
  unfold componentIntersection
  linarith

/-- All off-diagonal intersections are nonnegative, and each zero
diagonal term contributes zero to the difference sum. -/
theorem intersection_difference_term_nonneg
    (M : V → V → ℝ) (u : V → ℝ)
    (hOff : ∀ i j, i ≠ j → 0 ≤ M i j)
    (i j : V) :
    0 ≤ M i j * (u i - u j)^2 := by
  by_cases h : i = j
  · subst j
    simp
  · exact mul_nonneg (hOff i j h) (sq_nonneg _)

/-- The numerical part of Faltings's Hodge index proof for a fibre:
a symmetric component intersection matrix orthogonal to its total
fibre and nonnegative off diagonal is negative semidefinite. -/
theorem componentIntersection_nonpos
    (M : V → V → ℝ) (u : V → ℝ)
    (hSym : ∀ i j, M i j = M j i)
    (hRow : ∀ i, ∑ j : V, M i j = 0)
    (hOff : ∀ i j, i ≠ j → 0 ≤ M i j) :
    componentIntersection M u u ≤ 0 := by
  rw [componentIntersection_eq_neg_difference M u hSym hRow]
  have hNonneg :
      0 ≤ (∑ i : V, ∑ j : V, M i j * (u i - u j)^2) :=
    Finset.sum_nonneg (fun i _ =>
      Finset.sum_nonneg (fun j _ =>
        intersection_difference_term_nonneg M u hOff i j))
  linarith

end ArithCoh.Faltings.Arithmetic
