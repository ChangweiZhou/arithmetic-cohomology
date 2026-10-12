module

public import RequestProject.Jorgenson.ForwardThetaGaussian
public import Mathlib.Tactic.Linarith

/-!
# Jorgenson forward sweep: full transverse Schur form

The imaginary transverse matrix has an arbitrary finite index set and all
off-diagonal entries. The expanded block and its shifted quadratic form
agree by direct algebra. The positivity and Gaussian results are true
finite-dimensional estimates, NOT assertions about infinite theta sums.

In the geometric application A=Im B, d=A^{-1}b, and
kappa=t-b^T A^{-1}b. Lattice reindexing, infinite sums and period geometry
are distinct subsequent obligations.
-/

@[expose] public noncomputable section

namespace ArithCoh.Jorgenson.ForwardThetaGaussian

open scoped BigOperators

/-- Expanded block with transverse matrix A and cross term encoded by d. -/
def fullBlockQuadratic {ι : Type*} (S : Finset ι)
    (A : ι → ι → ℝ) (m d : ι → ℝ) (κ n : ℝ) : ℝ :=
  (∑ i ∈ S, ∑ j ∈ S,
      (A i j * m i * m j +
        n * (A i j * (m i * d j + d i * m j)) +
        n ^ 2 * (A i j * d i * d j))) + κ * n ^ 2

/-- Complete square with arbitrary transverse/off-diagonal entries. -/
def shiftedBlockQuadratic {ι : Type*} (S : Finset ι)
    (A : ι → ι → ℝ) (m d : ι → ℝ) (κ n : ℝ) : ℝ :=
  (∑ i ∈ S, ∑ j ∈ S,
      A i j * (m i + n * d i) * (m j + n * d j)) + κ * n ^ 2

/-- Exact Schur completion (no positivity assumption). -/
theorem fullBlockQuadratic_complete_square {ι : Type*}
    (S : Finset ι) (A : ι → ι → ℝ) (m d : ι → ℝ) (κ n : ℝ) :
    fullBlockQuadratic S A m d κ n =
      shiftedBlockQuadratic S A m d κ n := by
  unfold fullBlockQuadratic shiftedBlockQuadratic
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

/-- Nonnegative transverse form controls the pinching normal exponent. -/
theorem fullBlockQuadratic_ge_normal {ι : Type*}
    (S : Finset ι) (A : ι → ι → ℝ) (m d : ι → ℝ) (κ n : ℝ)
    (hA : 0 ≤ ∑ i ∈ S, ∑ j ∈ S,
      A i j * (m i + n * d i) * (m j + n * d j)) :
    κ * n ^ 2 ≤ fullBlockQuadratic S A m d κ n := by
  rw [fullBlockQuadratic_complete_square]
  unfold shiftedBlockQuadratic
  exact le_add_of_nonneg_left hA

/-- Gaussian suppression of the n-th normal Fourier mode. -/
theorem fullBlockGaussian_le_normal {ι : Type*}
    (S : Finset ι) (A : ι → ι → ℝ) (m d : ι → ℝ) (κ n : ℝ)
    (hA : 0 ≤ ∑ i ∈ S, ∑ j ∈ S,
      A i j * (m i + n * d i) * (m j + n * d j)) :
    Real.exp (-Real.pi * fullBlockQuadratic S A m d κ n) ≤
      Real.exp (-Real.pi * κ * n ^ 2) := by
  have h := fullBlockQuadratic_ge_normal S A m d κ n hA
  apply Real.exp_le_exp.mpr
  have hc : -Real.pi ≤ 0 := neg_nonpos.mpr Real.pi_pos.le
  have hmul := mul_le_mul_of_nonpos_left h hc
  convert hmul using 1 <;> ring

/-- Scalar inequality for a centered fractional lattice shift. -/
theorem centered_shift_square_lower (x r : ℝ)
    (hr : r ^ 2 ≤ (1 / 4 : ℝ)) :
    x ^ 2 / 2 - 1 / 4 ≤ (x + r) ^ 2 := by
  nlinarith [sq_nonneg (x + 2 * r)]

/-- A coordinatewise centered estimate summed over a finite index set. -/
theorem finite_centered_shift_square_lower {ι : Type*}
    (S : Finset ι) (x r : ι → ℝ)
    (hr : ∀ i ∈ S, (r i) ^ 2 ≤ (1 / 4 : ℝ)) :
    (∑ i ∈ S, ((x i) ^ 2 / 2 - 1 / 4)) ≤
      (∑ i ∈ S, (x i + r i) ^ 2) := by
  apply Finset.sum_le_sum
  intro i hi
  exact centered_shift_square_lower (x i) (r i) (hr i hi)

/-- Actual finite Gaussian envelope, without postulating summability. -/
theorem finite_centered_shift_gaussian_envelope {ι : Type*}
    (S : Finset ι) (x r : ι → ℝ) (c : ℝ)
    (hc : 0 ≤ c) (hr : ∀ i ∈ S, (r i) ^ 2 ≤ (1 / 4 : ℝ)) :
    Real.exp (-c * (∑ i ∈ S, (x i + r i) ^ 2)) ≤
      Real.exp (-c * (∑ i ∈ S, ((x i) ^ 2 / 2 - 1 / 4))) := by
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonpos_left
    (finite_centered_shift_square_lower S x r hr) (neg_nonpos.mpr hc)

end ArithCoh.Jorgenson.ForwardThetaGaussian
