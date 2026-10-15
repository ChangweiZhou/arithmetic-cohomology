module

public import RequestProject.Jorgenson.ForwardOriginalShiftedCotangentRowCore
public import Mathlib.Analysis.Complex.UpperHalfPlane.Exp
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! Exact original arbitrary-shift cotangent-to-nome declarations, importing the accepted cotangent owner.
Validation status is recorded in the separate source-bound verification receipt. -/

@[expose] public noncomputable section

open Complex

namespace ArithCoh.Jorgenson.ForwardElliptic

def actualEllipticNome (a b : ℝ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * upperShift a b)

theorem actualEllipticNome_norm_lt_one (a b : ℝ) (hb : 0 < b) :
    ‖actualEllipticNome a b‖ < 1 := by
  have hz : 0 < (upperShift a b).im := by rw [upperShift_im]; exact hb
  exact UpperHalfPlane.norm_exp_two_pi_I_lt_one
    ⟨upperShift a b, hz⟩

theorem actualEllipticNome_ne_one (a b : ℝ) (hb : 0 < b) :
    actualEllipticNome a b ≠ 1 := by
  intro h
  have hn := actualEllipticNome_norm_lt_one a b hb
  rw [h, norm_one] at hn
  exact (lt_irrefl (1 : ℝ)) hn

/-- The lower/upper spectral shifts are true complex conjugates;
this identity is what keeps the general-a row real. -/
theorem lowerShift_eq_conj_upperShift (a b : ℝ) :
    lowerShift a b = (starRingEnd ℂ) (upperShift a b) := by
  apply Complex.ext
  · simp [lowerShift, upperShift, Complex.mul_re]
  · simp [lowerShift, upperShift, Complex.mul_im]

/-- The cotangent's genuine q-expression at the nonreal upper period,
including its i-factor and denominator. -/
theorem ellipticUpperCot_eq_nomeRatio (a b : ℝ) (hb : 0 < b) :
    Complex.cot ((Real.pi : ℂ) * upperShift a b) =
      -Complex.I *
        ((1 + actualEllipticNome a b) /
          (1 - actualEllipticNome a b)) := by
  have hq : 1 - actualEllipticNome a b ≠ 0 :=
    sub_ne_zero.mpr (Ne.symm (actualEllipticNome_ne_one a b hb))
  rw [Complex.cot_pi_eq_exp_ratio]
  unfold actualEllipticNome
  field_simp [hq, Complex.I_ne_zero]
  ring_nf
  simp [Complex.I_sq]

/-- Real-part algebra, with no restriction that q be real. -/
theorem nomeRatio_real_eq_one_add (q : ℂ) (hq : q ≠ 1) :
    ((1 + q) / (1 - q)).re =
      1 + 2 * (q / (1 - q)).re := by
  have hden : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq)
  have hid : (1 + q) / (1 - q) = 1 + 2 * (q / (1 - q)) := by
    field_simp [hden]
    ring
  exact (congrArg Complex.re hid).trans (by simp [Complex.add_re, Complex.mul_re])

/-- True shifted lattice-row cotangent expression, rewritten in
terms of the original nonreal elliptic nome. -/
theorem actualShiftedPairedRow_eq_nome (a b : ℝ) (hb : 0 < b) :
    actualShiftedPairedRow a b =
      ((Real.pi : ℂ) / (b : ℂ)) *
        (((1 + actualEllipticNome a b) /
          (1 - actualEllipticNome a b)).re : ℂ) := by
  let q := actualEllipticNome a b
  let R : ℂ := (1 + q) / (1 - q)
  have hcot := ellipticUpperCot_eq_nomeRatio a b hb
  have hbar : Complex.cot ((Real.pi : ℂ) * lowerShift a b) =
      (starRingEnd ℂ) (Complex.cot ((Real.pi : ℂ) * upperShift a b)) := by
    rw [lowerShift_eq_conj_upperShift]
    simpa only [map_mul, Complex.conj_ofReal] using
      Complex.cot_conj ((Real.pi : ℂ) * upperShift a b)
  have hsum : (starRingEnd ℂ) R + R = 2 * (R.re : ℂ) := by
    apply Complex.ext
    · simp [Complex.add_re, Complex.conj_re, two_mul]
    · simp [Complex.add_im, Complex.conj_im]
  have hbne : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  rw [actualShiftedPairedRow_eq_cot a b hb, hbar, hcot]
  have hcotbar :
      (starRingEnd ℂ) (-Complex.I * R) = Complex.I * (starRingEnd ℂ) R := by
    simp [map_mul]
  rw [hcotbar]
  calc
    _ = ((Real.pi : ℂ) / (2 * (b : ℂ))) *
        ((starRingEnd ℂ) R + R) := by
      field_simp [hbne, Complex.I_ne_zero] <;> ring
    _ = _ := by
      rw [hsum]
      field_simp [hbne] <;> ring

/-- This is the actual sum-minus-continuum-integral remainder for
any real shift a and positive b, with no assumption on q's phase. -/
theorem actualShiftedRow_residual_eq_nome (a b : ℝ) (hb : 0 < b) :
    actualShiftedPairedRow a b - (Real.pi : ℂ) / (b : ℂ) =
      (2 * (Real.pi : ℂ) / (b : ℂ)) *
        ((actualEllipticNome a b /
          (1 - actualEllipticNome a b)).re : ℂ) := by
  rw [actualShiftedPairedRow_eq_nome a b hb,
    nomeRatio_real_eq_one_add
      (actualEllipticNome a b)
      (actualEllipticNome_ne_one a b hb)]
  push_cast
  ring

/-- Exact multiplicative nome law for the original m-th positive
Fourier row. The period's real part is not discarded. -/
theorem actualEllipticNome_scale_nat (a b : ℝ) (m : ℕ) :
    actualEllipticNome ((m : ℝ) * a) ((m : ℝ) * b) =
      actualEllipticNome a b ^ m := by
  unfold actualEllipticNome upperShift
  have hexponent :
      2 * (Real.pi : ℂ) * Complex.I *
         (((m : ℝ) * a : ℝ) +
            (((m : ℝ) * b : ℝ) : ℂ) * Complex.I) =
      (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I *
        ((a : ℂ) + (b : ℂ) * Complex.I)) := by
    push_cast
    ring
  rw [hexponent, Complex.exp_nat_mul]

end ArithCoh.Jorgenson.ForwardElliptic
