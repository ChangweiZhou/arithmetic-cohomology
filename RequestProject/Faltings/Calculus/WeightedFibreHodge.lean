import RequestProject.Faltings.IntersectionMatrixRadical
import Mathlib.Tactic

/-!
# Faltings (1984), Theorem 4(a): fibres with non-unit multiplicities

The existing numerical Hodge-index theorem treated a symmetric component
matrix M satisfying `sum_j M_ij = 0`. This is only the REDUCED fibre case.
The original argument on pp. 408–409 begins with a fibre

    F_v = sum_i a_i C_i,    a_i > 0,

and assumes (C_i,F_v)=0, i.e. `sum_j M_ij*a_j=0`.
The radical in the ORIGINAL component basis is the line spanned by
`a`, not necessarily the constant coefficient line.

Below we derive the general case from the already verified row-zero theorem
by diagonal rescaling: N_ij=a_i*M_ij*a_j, b_i=u_i/a_i. Crucially both
the nonpositive quadratic form and its equality case are derived from
the actual weighted row relation. No sign or definiteness is a premise.

This closes the NUMERICAL part for arbitrary positive multiplicities.
Producing M from intersections of irreducible components in an actual
regular arithmetic surface remains an independent geometric obligation.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace ArithCoh.Faltings.Calculus

open ArithCoh.Faltings.Arithmetic

variable {V : Type*} [Fintype V]

/-- The diagonal normalization of the original component-intersection
matrix, with a_i the full fibre multiplicities. -/
def scaledFibreMatrix (M : V → V → ℝ) (a : V → ℝ) (i j : V) : ℝ :=
  a i * M i j * a j

/-- Coefficients of a divisor `D = sum_i u_i C_i` in the
rescaled component basis `a_i C_i`. -/
def fibreRatio (a u : V → ℝ) (i : V) : ℝ :=
  u i / a i

/-- Geometric symmetry of intersections is preserved under rescaling. -/
theorem scaledFibreMatrix_symmetric
    (M : V → V → ℝ) (a : V → ℝ)
    (hSym : ∀ i j, M i j = M j i)
    (i j : V) :
    scaledFibreMatrix M a i j = scaledFibreMatrix M a j i := by
  unfold scaledFibreMatrix
  rw [hSym i j]
  ring

/-- (C_i,F)=0 supplies the row-zero identity for the scaled
matrix, without assuming reduced fibres or equal multiplicities. -/
theorem scaledFibreMatrix_row_zero
    (M : V → V → ℝ) (a : V → ℝ)
    (hFibre : ∀ i, ∑ j : V, M i j * a j = 0)
    (i : V) :
    (∑ j : V, scaledFibreMatrix M a i j) = 0 := by
  unfold scaledFibreMatrix
  calc
    (∑ j : V, a i * M i j * a j) =
        a i * (∑ j : V, M i j * a j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = 0 := by rw [hFibre i]; ring

/-- Nonnegative off-diagonal component intersections remain so
after positive rescaling by the actual fibre multiplicities. -/
theorem scaledFibreMatrix_off_nonneg
    (M : V → V → ℝ) (a : V → ℝ)
    (ha : ∀ i, 0 < a i)
    (hOff : ∀ i j, i ≠ j → 0 ≤ M i j)
    (i j : V) (hij : i ≠ j) :
    0 ≤ scaledFibreMatrix M a i j := by
  unfold scaledFibreMatrix
  exact mul_nonneg
    (mul_nonneg (le_of_lt (ha i)) (hOff i j hij))
    (le_of_lt (ha j))

/-- Positive edges are preserved in BOTH directions, so connectivity
of the original intersection graph gives connectivity of the
rescaled graph without an additional hypothesis. -/
theorem scaledFibreMatrix_reachable
    (M : V → V → ℝ) (a : V → ℝ)
    (ha : ∀ i, 0 < a i)
    {i j : V} (h : MatrixReachable M i j) :
    MatrixReachable (scaledFibreMatrix M a) i j := by
  induction h with
  | refl v => exact MatrixReachable.refl v
  | edge hij =>
      exact MatrixReachable.edge
        (mul_pos (mul_pos (ha _) hij) (ha _))
  | symm _ ih => exact MatrixReachable.symm ih
  | trans _ _ ih₁ ih₂ => exact MatrixReachable.trans ih₁ ih₂

/-- The quadratic intersection number of D in the ORIGINAL component
basis equals the rescaled reduced-fibre quadratic form on b_i=u_i/a_i.
This is an exact identity, not an abstractly assumed isometry. -/
theorem componentIntersection_eq_scaled
    (M : V → V → ℝ) (a u : V → ℝ)
    (ha : ∀ i, 0 < a i) :
    componentIntersection M u u =
      componentIntersection (scaledFibreMatrix M a)
        (fibreRatio a u) (fibreRatio a u) := by
  unfold componentIntersection
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  unfold scaledFibreMatrix fibreRatio
  field_simp [ne_of_gt (ha i), ne_of_gt (ha j)]
  ring

/-- Faltings 1984 p.409's literal weighted difference-square identity:
(D,D) = -1/2 sum_ij (a_i C_i,a_j C_j)*(b_i-b_j)^2. -/
theorem fibreIntersection_weighted_difference_formula
    (M : V → V → ℝ) (a u : V → ℝ)
    (ha : ∀ i, 0 < a i)
    (hSym : ∀ i j, M i j = M j i)
    (hFibre : ∀ i, ∑ j : V, M i j * a j = 0) :
    componentIntersection M u u =
      -(1 / 2 : ℝ) * (∑ i : V, ∑ j : V,
        scaledFibreMatrix M a i j *
          (fibreRatio a u i - fibreRatio a u j) ^ 2) := by
  rw [componentIntersection_eq_scaled M a u ha]
  exact componentIntersection_eq_neg_difference
    (scaledFibreMatrix M a) (fibreRatio a u)
    (scaledFibreMatrix_symmetric M a hSym)
    (scaledFibreMatrix_row_zero M a hFibre)

/-- Hodge index Theorem 4(a), numerical sign for an arbitrary
positive-multiplicity connected or disconnected fibre. -/
theorem fibreIntersection_nonpos
    (M : V → V → ℝ) (a u : V → ℝ)
    (ha : ∀ i, 0 < a i)
    (hSym : ∀ i j, M i j = M j i)
    (hFibre : ∀ i, ∑ j : V, M i j * a j = 0)
    (hOff : ∀ i j, i ≠ j → 0 ≤ M i j) :
    componentIntersection M u u ≤ 0 := by
  rw [componentIntersection_eq_scaled M a u ha]
  exact componentIntersection_nonpos
    (scaledFibreMatrix M a) (fibreRatio a u)
    (scaledFibreMatrix_symmetric M a hSym)
    (scaledFibreMatrix_row_zero M a hFibre)
    (scaledFibreMatrix_off_nonneg M a ha hOff)

/-- Hodge index Theorem 4(a), numerical equality case with CORRECT
multiplicities: (D,D)=0 exactly for D=c F_v=c sum_i a_i C_i.
The earlier reduced-fibre kernel statement did not establish this. -/
theorem fibreIntersection_zero_iff_multiple_of_full_fibre
    (M : V → V → ℝ) (a u : V → ℝ)
    (ha : ∀ i, 0 < a i)
    (hSym : ∀ i j, M i j = M j i)
    (hFibre : ∀ i, ∑ j : V, M i j * a j = 0)
    (hOff : ∀ i j, i ≠ j → 0 ≤ M i j)
    (hConnected : ∀ i j, MatrixReachable M i j)
    (base : V) :
    componentIntersection M u u = 0 ↔
      ∃ c : ℝ, ∀ i : V, u i = c * a i := by
  rw [componentIntersection_eq_scaled M a u ha]
  have hScaledConnected :
      ∀ i j, MatrixReachable (scaledFibreMatrix M a) i j :=
    fun i j => scaledFibreMatrix_reachable M a ha (hConnected i j)
  rw [componentIntersection_zero_iff_fibre
    (scaledFibreMatrix M a)
    (scaledFibreMatrix_symmetric M a hSym)
    (scaledFibreMatrix_row_zero M a hFibre)
    (scaledFibreMatrix_off_nonneg M a ha hOff)
    hScaledConnected base (fibreRatio a u)]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    intro i
    exact (div_eq_iff (ne_of_gt (ha i))).mp (hc i)
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    intro i
    unfold fibreRatio
    rw [hc i]
    field_simp [ne_of_gt (ha i)]

end ArithCoh.Faltings.Calculus
