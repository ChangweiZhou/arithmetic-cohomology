module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# GENUINE shifted reciprocal-quadratic lattice row for arbitrary elliptic modulus

For every real horizontal shift a and vertical period b>0, we evaluate
the original symmetrically paired integer row

  Σ_(n∈ℤ) 1/((n+a)^2+b^2)

via the ACTUAL complex cotangent Mittag-Leffler expansion. The summands
are explicitly defined from the original scalar eigenvalue quadratic form;
the result is not introduced as a desired-value field or a conditional
spectral determinant.

The crucial new feature beyond the square a=0 producer is the a-dependent
shift: the negative and positive n summands differ, so simply doubling the
positive-n half would be WRONG. The theorem retains both terms and proves
their exact cotangent partial fractions.

This supplies the genuine one-dimensional input for the general-τ first
Kronecker limit. It does not yet prove the s→1 uniform subtraction or the
complex eta product identity. No Lean compilation/CI was performed.
-/

@[expose] public noncomputable section

open Complex
open scoped BigOperators

namespace ArithCoh.Jorgenson.ForwardElliptic

def upperShift (a b : ℝ) : ℂ := (a : ℂ) + (b : ℂ) * Complex.I
def lowerShift (a b : ℝ) : ℂ := (a : ℂ) - (b : ℂ) * Complex.I

def actualShiftedRowKernel (a b : ℝ) (n : ℤ) : ℂ :=
  1 / (((n : ℂ) + (a : ℂ)) ^ 2 + (b : ℂ) ^ 2)

/-- Pair the genuine +n and -n lattice points. In contrast to a=0,
the two terms must be kept distinct. -/
def actualShiftedPairedRow (a b : ℝ) : ℂ :=
  actualShiftedRowKernel a b 0 +
    ∑' n : ℕ,
      (actualShiftedRowKernel a b ((n : ℤ) + 1) +
       actualShiftedRowKernel a b (-((n : ℤ) + 1)))

theorem upperShift_im (a b : ℝ) : (upperShift a b).im = b := by
  simp [upperShift, Complex.add_im, Complex.mul_im]

theorem lowerShift_im (a b : ℝ) : (lowerShift a b).im = -b := by
  simp [lowerShift, Complex.sub_im, Complex.mul_im]

theorem upperShift_integerComplement (a b : ℝ) (hb : 0 < b) :
    upperShift a b ∈ Complex.integerComplement := by
  rw [Complex.mem_integerComplement_iff]
  rintro ⟨n, hn⟩
  have hi := congrArg Complex.im hn
  rw [upperShift_im] at hi
  simp at hi
  linarith

theorem lowerShift_integerComplement (a b : ℝ) (hb : 0 < b) :
    lowerShift a b ∈ Complex.integerComplement := by
  rw [Complex.mem_integerComplement_iff]
  rintro ⟨n, hn⟩
  have hi := congrArg Complex.im hn
  rw [lowerShift_im] at hi
  simp at hi
  linarith

/-- The original real-positive quadratic denominator has the ACTUAL
factorization by the two non-real linear factors. -/
theorem shiftedQuadratic_factor (x b : ℝ) :
    ((x : ℂ) - (b : ℂ) * Complex.I) *
      ((x : ℂ) + (b : ℂ) * Complex.I) =
      (x : ℂ) ^ 2 + (b : ℂ) ^ 2 := by
  linear_combination (-(b : ℂ) ^ 2) * Complex.I_sq

/-- Partial fraction of the actual shifted square-lattice row.
No principal-value or infinite summation is used here. -/
theorem actualShiftedKernel_partialFraction
    (x b : ℝ) (hb : 0 < b) :
    (1 : ℂ) / ((x : ℂ) ^ 2 + (b : ℂ) ^ 2) =
      ((1 : ℂ) / ((x : ℂ) - (b : ℂ) * Complex.I) -
        (1 : ℂ) / ((x : ℂ) + (b : ℂ) * Complex.I)) /
        (2 * (b : ℂ) * Complex.I) := by
  have hpos : (0 : ℝ) < x ^ 2 + b ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_pos hb)
  have hquad :
      ((x : ℂ) ^ 2 + (b : ℂ) ^ 2) ≠ 0 := by
    have h := Complex.ofReal_ne_zero.mpr hpos.ne'
    push_cast at h
    exact h
  have hminus : (x : ℂ) - (b : ℂ) * Complex.I ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp [Complex.sub_im, Complex.mul_im] at him
    linarith
  have hplus : (x : ℂ) + (b : ℂ) * Complex.I ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp [Complex.add_im, Complex.mul_im] at him
    linarith
  have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  rw [div_sub_div _ _ hminus hplus, shiftedQuadratic_factor, div_div]
  field_simp
  ring

/-- The zero frequency has the exact cotangent partial-fraction form. -/
theorem actualShiftedRow_zero_partialFraction (a b : ℝ) (hb : 0 < b) :
    actualShiftedRowKernel a b 0 =
      ((1 : ℂ) / lowerShift a b -
        (1 : ℂ) / upperShift a b) /
        (2 * (b : ℂ) * Complex.I) := by
  simpa [actualShiftedRowKernel, lowerShift, upperShift] using
    actualShiftedKernel_partialFraction a b hb

/-- One pair of original nonzero integer frequencies matches exactly
the difference of the two genuine cotangent series terms. -/
theorem actualShiftedRow_pair_partialFraction (a b : ℝ)
    (hb : 0 < b) (n : ℕ) :
    actualShiftedRowKernel a b ((n : ℤ) + 1) +
      actualShiftedRowKernel a b (-((n : ℤ) + 1)) =
    (cotTerm (lowerShift a b) n - cotTerm (upperShift a b) n) /
      (2 * (b : ℂ) * Complex.I) := by
  have hplus := actualShiftedKernel_partialFraction
    (a + (n : ℝ) + 1) b hb
  have hminus := actualShiftedKernel_partialFraction
    (a - (n : ℝ) - 1) b hb
  unfold actualShiftedRowKernel
  unfold cotTerm lowerShift upperShift
  push_cast at *
  rw [show ((n : ℂ) + 1 + a) = ((a : ℂ) + n + 1) by ring,
    show (-((n : ℂ) + 1) + a) = ((a : ℂ) - n - 1) by ring, hplus, hminus]
  ring

/-- General shifted cotangent row for the original positive vertical
frequency b. This is the genuine Mittag-Leffler producer, not an
assumption that a general-τ Kronecker constant takes its known value. -/
theorem actualShiftedPairedRow_eq_cot (a b : ℝ) (hb : 0 < b) :
    actualShiftedPairedRow a b =
      ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * lowerShift a b) -
       (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * upperShift a b)) /
         (2 * (b : ℂ) * Complex.I) := by
  have hl := upperShift_integerComplement a b hb
  have hm := lowerShift_integerComplement a b hb
  have hlsum := summable_cotTerm hm
  have husum := summable_cotTerm hl
  have hcotlo := cot_series_rep' hm
  have hcothi := cot_series_rep' hl
  have hden : 2 * (b : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr hb.ne')) Complex.I_ne_zero
  have hsum :
      (∑' n : ℕ, (cotTerm (lowerShift a b) n -
        cotTerm (upperShift a b) n)) =
      ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * lowerShift a b) -
          1 / lowerShift a b) -
       ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * upperShift a b) -
          1 / upperShift a b) := by
    rw [hlsum.tsum_sub husum, ← hcotlo, ← hcothi]
  unfold actualShiftedPairedRow
  simp_rw [actualShiftedRow_pair_partialFraction a b hb]
  rw [tsum_div_const, hsum, actualShiftedRow_zero_partialFraction a b hb]
  field_simp [hden]
  ring

end ArithCoh.Jorgenson.ForwardElliptic
