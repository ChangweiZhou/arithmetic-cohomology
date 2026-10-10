import RequestProject.Faltings.Calculus.RepeatedPointGreenMetric
import Mathlib.Tactic

/-!
# Faltings (1984), Theorem 1(iii): diagonal residue-frame covariance

Source: Faltings, *Calculus on Arithmetic Surfaces*, pp. 390-396.
The diagonal log Green datum is NOT a scalar independent of a local
parameter. If w = u z near P and |u(P)| = a > 0, the log fibre norm
in the w^{-1} frame differs from that in the z^{-1} frame by -log a.

This module proves the exact *finite-divisor* covariance for arbitrary
multiplicities, including repeated and negative occurrences, from the
previous explicit insertion potential. It does not assume an insertion
isometry or claim to construct the actual cotangent fibre. The separate
analytic proof that rho comes from a normalized Green singularity is
required; see the companion limit lemma.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace ArithCoh.Faltings.Calculus

open ArithCoh.Faltings.Arithmetic

variable {P : Type*} [Fintype P] [DecidableEq P]

/-- A change of residue frame contributes only on the diagonal. -/
def diagonalFrameKernel (shift : P → ℝ) (p q : P) : ℝ :=
  if p = q then shift p else 0

private theorem regularizedKernel_split (G : P → P → ℝ)
    (rho : P → ℝ) (p q : P) :
    diagonalRegularizedGreenLog G rho p q =
      offDiagonalLogKernel (fun i j => Real.log (G i j)) p q +
        diagonalFrameKernel rho p q := by
  by_cases h : p = q
  · subst q
    simp [diagonalRegularizedGreenLog, offDiagonalLogKernel, diagonalFrameKernel]
  · simp [diagonalRegularizedGreenLog, offDiagonalLogKernel, diagonalFrameKernel,
      h]

private theorem intersection_add_kernel
    (A B : P → P → ℝ) (D : P → ℝ) :
    componentIntersection (fun p q => A p q + B p q) D D =
      componentIntersection A D D + componentIntersection B D D := by
  unfold componentIntersection
  simp only [mul_add, add_mul, Finset.sum_add_distrib]

private theorem diagonalFrameKernel_intersection
    (rho D : P → ℝ) :
    componentIntersection (diagonalFrameKernel rho) D D =
      ∑ p : P, D p * rho p * D p := by
  unfold componentIntersection
  apply Finset.sum_congr rfl
  intro p _
  simp [diagonalFrameKernel, Finset.sum_ite_eq', Finset.mem_univ]

private theorem regularizedKernel_intersection
    (G : P → P → ℝ) (rho D : P → ℝ) :
    componentIntersection (diagonalRegularizedGreenLog G rho) D D =
      componentIntersection
        (offDiagonalLogKernel (fun i j => Real.log (G i j))) D D +
          ∑ p : P, D p * rho p * D p := by
  have h :
      diagonalRegularizedGreenLog G rho =
        (fun p q => offDiagonalLogKernel (fun i j => Real.log (G i j)) p q +
          diagonalFrameKernel rho p q) := by
    funext p q
    exact regularizedKernel_split G rho p q
  rw [h, intersection_add_kernel,
    diagonalFrameKernel_intersection]

/-- The original repeated-point Green log potential is the sum of a
frame-INDEPENDENT off-diagonal Green term and a frame-DEPENDENT
triangular exponent n(n+1)/2 times the tangent log norm at each point.

The n(n+1)/2 coefficient is forced by the fact that O((n+1)P)|_P
has the (n+1)-st tensor power of the tangent fibre. -/
theorem repeatedPointGreenLogMetric_normal_form
    (G : P → P → ℝ) (rho D : P → ℝ) :
    repeatedPointGreenLogMetric G rho D =
      (1 / 2 : ℝ) *
        componentIntersection
          (offDiagonalLogKernel (fun i j => Real.log (G i j))) D D +
      ∑ p : P, (D p * (D p + 1) / 2) * rho p := by
  have hcoeff :
      (1 / 2 : ℝ) * (∑ p : P, D p * rho p * D p) -
      (1 / 2 : ℝ) * (∑ p : P, D p * rho p) +
        ∑ p : P, D p * rho p =
      ∑ p : P, (D p * (D p + 1) / 2) * rho p := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    ring
  unfold repeatedPointGreenLogMetric pairOccurrencePotential tangentFibreLogContribution
  rw [regularizedKernel_intersection G rho D]
  simp only [diagonalRegularizedGreenLog, if_pos rfl]
  calc
    (1 / 2 : ℝ) *
        ((componentIntersection
            (offDiagonalLogKernel (fun i j => Real.log (G i j))) D D +
          ∑ p : P, D p * rho p * D p) -
          ∑ p : P, D p * rho p) + ∑ p : P, D p * rho p =
      (1 / 2 : ℝ) *
        componentIntersection
          (offDiagonalLogKernel (fun i j => Real.log (G i j))) D D +
        ((1 / 2 : ℝ) * (∑ p : P, D p * rho p * D p) -
          (1 / 2 : ℝ) * (∑ p : P, D p * rho p) +
          ∑ p : P, D p * rho p) := by ring
    _ = _ := by rw [hcoeff]

/-- Change all diagonal frames by positive real factors a_p. The
transformed log norm of z_p^{-1} is rho_p - log a_p. There is NO
assumption that the determinant-line isometry already exists. -/
theorem repeatedPointGreenLogMetric_frame_change
    (G : P → P → ℝ) (rho logScale D : P → ℝ) :
    repeatedPointGreenLogMetric G (fun p => rho p - logScale p) D =
      repeatedPointGreenLogMetric G rho D -
        ∑ p : P, (D p * (D p + 1) / 2) * logScale p := by
  rw [repeatedPointGreenLogMetric_normal_form,
    repeatedPointGreenLogMetric_normal_form]
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

/-- Every point insertion uses the quotient O(D+P)|_P; changing the
tangent frame at p by a_p changes its log norm by exactly
 -(n_p+1) log(a_p), not merely -log(a_p). -/
theorem greenInsertionFibreLog_frame_change
    (G : P → P → ℝ) (rho logScale D : P → ℝ) (p : P) :
    greenInsertionFibreLog G (fun q => rho q - logScale q) D p =
      greenInsertionFibreLog G rho D p -
        (D p + 1) * logScale p := by
  have hterm (q : P) :
      D q * diagonalRegularizedGreenLog G (fun k => rho k - logScale k) p q =
        D q * diagonalRegularizedGreenLog G rho p q -
          (if p = q then D q * logScale p else 0) := by
    by_cases h : p = q
    · subst q
      simp [diagonalRegularizedGreenLog]
      ring
    · simp [diagonalRegularizedGreenLog, h]
  have hsum :
      (∑ q : P,
        D q * diagonalRegularizedGreenLog G (fun k => rho k - logScale k) p q) =
      ∑ q : P,
        (D q * diagonalRegularizedGreenLog G rho p q -
          (if p = q then D q * logScale p else 0)) := by
    apply Finset.sum_congr rfl
    intro q _
    exact hterm q
  unfold greenInsertionFibreLog
  rw [hsum, Finset.sum_sub_distrib]
  have hdiag :
      (∑ q : P, if p = q then D q * logScale p else 0) =
        D p * logScale p := by
    simp [Finset.sum_ite_eq', Finset.mem_univ]
  rw [hdiag]
  ring

/-- The exponential numerical factor has the right determinant-frame
character, with exponent n(n+1)/2 at each point. -/
theorem repeatedPointGreenNormScale_frame_change
    (G : P → P → ℝ) (rho logScale D : P → ℝ) :
    repeatedPointGreenNormScale G (fun p => rho p - logScale p) D =
      repeatedPointGreenNormScale G rho D *
        Real.exp (-∑ p : P, (D p * (D p + 1) / 2) * logScale p) := by
  unfold repeatedPointGreenNormScale
  rw [repeatedPointGreenLogMetric_frame_change, Real.exp_sub]
  rw [Real.exp_neg, div_eq_mul_inv]

end ArithCoh.Faltings.Calculus
