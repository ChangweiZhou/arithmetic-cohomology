import RequestProject.Faltings.Calculus.RepeatedPointGreenMetric
import Mathlib.Analysis.Normed.Field.Basic

/-!
# Faltings 1984 §3, conditional reverse Theorem 1: framed determinant norms

The backwards §4 RR gate is the isometry of the *original* cohomological
determinant insertion. This file does not assume such an isometry. Given a
chosen NONZERO complex coordinate on each (hypothetical geometric)
one-dimensional determinant line, we EXPLICITLY DEFINE a Hermitian line
norm from the already proved repeated-point Green potential.

We then DERIVE:
* positivity on nonzero vectors;
* the exact point insertion isometry, including same-point repetitions;
* two-point order independence of framed insertion maps;
* invariance under arbitrary changes of nonzero determinant frames;
* compatibility of a constant metric rescaling with the Euler-characteristic
  shift under insertion.

The only earlier inputs are a symmetric off-diagonal Green kernel,
a finite diagonal residue log norm rho, nonzero determinant frames, and
the independent usual dimension shift chi(D+p)=chi(D)+1 for rescaling.
There is NO hypothesis asserting the final insertion isometry, no
arithmetic RR premise, and no custom axiom.

To instantiate Faltings Theorem 1, the actual geometric determinant lines
and the maps from DRR.Divisor.arithmeticInsertion must be identified with
these framed coordinates, the fibre Green norm must be the source's
admissible norm, and theta/Jacobian descent must be supplied. This
conditional construction is not itself that geometric identification.

Small import; WIP outside the umbrella root until focused typecheck.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace ArithCoh.Faltings.Calculus

variable {P : Type*} [Fintype P] [DecidableEq P]

/-- A nonzero framed complex determinant coordinate, with the exact
Green potential included in its squared-free (ordinary) norm. -/
def greenDeterminantFrameNorm
    (G : P → P → ℝ) (rho : P → ℝ)
    (frame : (P → ℝ) → ℂ) (D : P → ℝ) (z : ℂ) : ℝ :=
  ‖z‖ * repeatedPointGreenNormScale G rho D / ‖frame D‖

/-- The insertion isomorphism written in independently chosen complex
determinant frames. It is defined, not passed in as an isometry. -/
def greenDeterminantFrameInsertion
    (frame : (P → ℝ) → ℂ) (D : P → ℝ) (p : P) (z : ℂ) : ℂ :=
  (frame (insertPointWeight D p) / frame D) * z

/-- The determinant-frame norm is strictly positive on a nonzero vector.
All positivity follows from the constructed exponential Green product. -/
theorem greenDeterminantFrameNorm_pos
    (G : P → P → ℝ) (rho : P → ℝ)
    (frame : (P → ℝ) → ℂ)
    (hframe : ∀ D, frame D ≠ 0)
    (D : P → ℝ) (z : ℂ) (hz : z ≠ 0) :
    0 < greenDeterminantFrameNorm G rho frame D z := by
  unfold greenDeterminantFrameNorm
  exact div_pos
    (mul_pos (norm_pos_iff.mpr hz) (repeatedPointGreenNormScale_pos G rho D))
    (norm_pos_iff.mpr (hframe D))

/-- CONDITIONAL Theorem 1(iii), in complex determinant frames:
the constructed metric makes the original-shape determinant insertion
an isometry, with the independently constructed Green fibre factor.

Crucially the norm identity is the CONCLUSION, not a hypothesis. -/
theorem greenDeterminantFrameInsertion_isometry
    (G : P → P → ℝ) (rho : P → ℝ)
    (hSym : ∀ p q, G p q = G q p)
    (frame : (P → ℝ) → ℂ)
    (hframe : ∀ D, frame D ≠ 0)
    (D : P → ℝ) (p : P) (z : ℂ) :
    greenDeterminantFrameNorm G rho frame (insertPointWeight D p)
        (greenDeterminantFrameInsertion frame D p z) =
      greenDeterminantFrameNorm G rho frame D z *
        Real.exp (greenInsertionFibreLog G rho D p) := by
  unfold greenDeterminantFrameNorm greenDeterminantFrameInsertion
  rw [norm_mul, norm_div,
    repeatedPointGreenNormScale_insert G rho hSym D p]
  have hD : ‖frame D‖ ≠ 0 := norm_ne_zero_iff.mpr (hframe D)
  have hDp : ‖frame (insertPointWeight D p)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (hframe (insertPointWeight D p))
  field_simp [hD, hDp] <;> ring

/-- Two changes of divisor multiplicities commute even if the points
are equal. In particular diagonal regularization creates no collision
exception in the divisor combinatorics. -/
theorem insertPointWeight_comm
    (D : P → ℝ) (p q : P) :
    insertPointWeight (insertPointWeight D p) q =
      insertPointWeight (insertPointWeight D q) p := by
  funext x
  simp only [insertPointWeight, Pi.add_apply]
  ring

/-- The ACTUAL framed insertion scalars compose independently of insertion
order. This is the determinant-line coordinate cocycle, as distinct
from merely comparing Green metric factors. -/
theorem greenDeterminantFrameInsertion_comm
    (frame : (P → ℝ) → ℂ)
    (hframe : ∀ D, frame D ≠ 0)
    (D : P → ℝ) (p q : P) (z : ℂ) :
    greenDeterminantFrameInsertion frame (insertPointWeight D p) q
        (greenDeterminantFrameInsertion frame D p z) =
      greenDeterminantFrameInsertion frame (insertPointWeight D q) p
        (greenDeterminantFrameInsertion frame D q z) := by
  unfold greenDeterminantFrameInsertion
  rw [insertPointWeight_comm D p q]
  have hD : frame D ≠ 0 := hframe D
  have hp : frame (insertPointWeight D p) ≠ 0 :=
    hframe (insertPointWeight D p)
  have hq : frame (insertPointWeight D q) ≠ 0 :=
    hframe (insertPointWeight D q)
  field_simp [hD, hp, hq] <;> ring

/-- The constructed metric is frame independent: when coordinates and
the nonzero determinant frame are both multiplied by u, the numerical
Hermitian norm is unchanged. -/
theorem greenDeterminantFrameNorm_change_frame
    (G : P → P → ℝ) (rho : P → ℝ)
    (frame : (P → ℝ) → ℂ)
    (hframe : ∀ D, frame D ≠ 0)
    (u : (P → ℝ) → ℂ) (hu : ∀ D, u D ≠ 0)
    (D : P → ℝ) (z : ℂ) :
    greenDeterminantFrameNorm G rho
        (fun E => u E * frame E) D (u D * z) =
      greenDeterminantFrameNorm G rho frame D z := by
  unfold greenDeterminantFrameNorm
  rw [norm_mul, norm_mul]
  have hU : ‖u D‖ ≠ 0 := norm_ne_zero_iff.mpr (hu D)
  have hD : ‖frame D‖ ≠ 0 := norm_ne_zero_iff.mpr (hframe D)
  field_simp [hU, hD] <;> ring

/-- Every original admissible constant metric rescaling changes the
determinant norm by exp(t * chi), with t the LOG of the scale. -/
def scaledGreenDeterminantFrameNorm
    (G : P → P → ℝ) (rho : P → ℝ)
    (frame : (P → ℝ) → ℂ)
    (chi : (P → ℝ) → ℝ) (t : ℝ)
    (D : P → ℝ) (z : ℂ) : ℝ :=
  Real.exp (t * chi D) * greenDeterminantFrameNorm G rho frame D z

/-- Conditional Theorem 1(ii): scaling and point insertion commute.
The only additional hypothesis is the ordinary complex-fibre
Euler-characteristic shift under adding one point, not an isometry. -/
theorem scaledGreenDeterminantFrameInsertion_isometry
    (G : P → P → ℝ) (rho : P → ℝ)
    (hSym : ∀ p q, G p q = G q p)
    (frame : (P → ℝ) → ℂ)
    (hframe : ∀ D, frame D ≠ 0)
    (chi : (P → ℝ) → ℝ)
    (hChi : ∀ D p, chi (insertPointWeight D p) = chi D + 1)
    (t : ℝ) (D : P → ℝ) (p : P) (z : ℂ) :
    scaledGreenDeterminantFrameNorm G rho frame chi t (insertPointWeight D p)
        (greenDeterminantFrameInsertion frame D p z) =
      scaledGreenDeterminantFrameNorm G rho frame chi t D z *
        Real.exp t * Real.exp (greenInsertionFibreLog G rho D p) := by
  unfold scaledGreenDeterminantFrameNorm
  rw [hChi D p, mul_add, mul_one, Real.exp_add,
    greenDeterminantFrameInsertion_isometry G rho hSym frame hframe D p z]
  ring

end ArithCoh.Faltings.Calculus
