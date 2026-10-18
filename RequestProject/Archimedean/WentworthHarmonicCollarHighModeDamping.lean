module

public import RequestProject.Archimedean.WentworthTwoCircleFourierCoefficient
public import RequestProject.Archimedean.WentworthHarmonicAnnulusInteriorDamping
public import Mathlib.Tactic

set_option autoImplicit false

/-!
# ORIGINAL harmonic collar: damping of all modes absent at inner circle

This result uses the ACTUAL continuous periodic real harmonic collar,
its genuine two-sided Haar Fourier coefficients, and the ALREADY
CONSTRUCTED physical two-circle Robin/Wronskian identity.

Fix log radii a<b<c. For any nonzero signed Fourier frequency n whose
coefficient on circle a is ZERO, the coefficient on circle b equals

  sinh(|n|(b-a)) / sinh(|n|(c-a)) · coefficient(c),

hence is exponentially damped by exp(-|n|(c-b)). Its twice-weighted
coefficient has the uniform bound 4/(c-b)^2 times outer L² coefficient.

This is the key high-mode estimate for prescribed finite Fourier
inner data of original constrained minimizers. It has no external
PDE estimate as a premise: only smoothness and literal harmonicity
on the original collar. The remaining original geometric task is to
attach minimizer boundary constraints and transfer these inequalities
through the scalar chart to a UNIFORM H² bound.

No Lean compiler or axiom audit was run.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthCollar

open WentworthCircle Set
open scoped ContDiff Topology

/-- Exact harmonic interpolation between actual physical circles:
a nonzero mode absent at the INNER circle is determined at any
interior circle solely by its OUTER boundary value. -/
theorem harmonicCollar_coeff_interior_of_zero_inner
    (u : Plane → ℝ) (hu : ContDiff ℝ 2 u)
    (hper : ∀ t, Function.Periodic (fun θ => u (t, θ)) (2 * Real.pi))
    (a b c : ℝ) (hab : a < b) (hbc : b < c)
    (hharm : ∀ p ∈ Set.Icc (a, 0) (c, 2 * Real.pi), laplace u p = 0)
    (n : ℤ) (hn : n ≠ 0)
    (hZero : coeff (boundaryTrace u hu hper a) n = 0) :
    coeff (boundaryTrace u hu hper b) n =
      (((Real.sinh (frequency n * (b - a)) /
        Real.sinh (frequency n * (c - a)) : ℝ) : ℂ)) *
      coeff (boundaryTrace u hu hper c) n := by
  let omega : ℝ := frequency n
  let sb : ℝ := Real.sinh (omega * (b - a))
  let sc : ℝ := Real.sinh (omega * (c - a))
  let q : ℂ := coeff (collarRobinRemainder u hu hper a) n
  let ub : ℂ := coeff (boundaryTrace u hu hper b) n
  let uc : ℂ := coeff (boundaryTrace u hu hper c) n
  have homega : 0 < omega := by
    have hw : frequency n ≠ 0 := by
      exact fun h => hn ((frequency_eq_zero n).mp h)
    exact lt_of_le_of_ne (frequency_nonneg n) (Ne.symm hw)
  have hsc : 0 < sc :=
    (Real.sinh_pos_iff).mpr
      (mul_pos homega (sub_pos.mpr (hab.trans hbc)))
  have hscne : (sc : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hsc.ne'
  have hHarmAB :
      ∀ p ∈ Set.Icc (a, 0) (b, 2 * Real.pi), laplace u p = 0 := by
    intro p hp
    apply hharm p
    exact ⟨hp.1, hp.2.trans
      (Prod.mk_le_mk.mpr ⟨hbc.le, le_rfl⟩)⟩
  have hAB :
      (sb : ℂ) * q = -(omega : ℂ) * ub := by
    have h := collarRobinRemainder_twoCircle_coeff_mul_sinh
      u hu hper a b hab.le hHarmAB n
    change (sb : ℂ) * q =
      (omega : ℂ) *
        (((Real.exp (-(omega * (b - a))) : ℝ) : ℂ) *
          coeff (boundaryTrace u hu hper a) n - ub) at h
    simpa only [hZero, mul_zero, zero_sub, mul_neg, neg_mul] using h
  have hAC :
      (sc : ℂ) * q = -(omega : ℂ) * uc := by
    have h := collarRobinRemainder_twoCircle_coeff_mul_sinh
      u hu hper a c (hab.trans hbc).le hharm n
    change (sc : ℂ) * q =
      (omega : ℂ) *
        (((Real.exp (-(omega * (c - a))) : ℝ) : ℂ) *
          coeff (boundaryTrace u hu hper a) n - uc) at h
    simpa only [hZero, mul_zero, zero_sub, mul_neg, neg_mul] using h
  have hωne : (omega : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr homega.ne'
  have hCross : (sc : ℂ) * ub = (sb : ℂ) * uc := by
    apply (mul_left_cancel₀ hωne)
    calc
      (omega : ℂ) * ((sc : ℂ) * ub) =
          -((sc : ℂ) * ((sb : ℂ) * q)) := by rw [hAB]; ring
      _ = -((sb : ℂ) * ((sc : ℂ) * q)) := by ring
      _ = (omega : ℂ) * ((sb : ℂ) * uc) := by rw [hAC]; ring
  have hEq : ub = ((sb : ℂ) / (sc : ℂ)) * uc := by
    apply (mul_left_cancel₀ hscne)
    calc
      (sc : ℂ) * ub = (sb : ℂ) * uc := hCross
      _ = (sc : ℂ) * (((sb : ℂ) / (sc : ℂ)) * uc) := by
        field_simp [hscne]
  change ub = (((sb / sc : ℝ) : ℂ)) * uc
  rw [hEq]
  push_cast
  rfl

/-- Uniform exponential decay of every actual harmonic-collar
mode whose inner-circle Fourier coefficient vanishes; both
signed frequency orientations are retained. -/
theorem harmonicCollar_coeff_interior_norm_le_of_zero_inner
    (u : Plane → ℝ) (hu : ContDiff ℝ 2 u)
    (hper : ∀ t, Function.Periodic (fun θ => u (t, θ)) (2 * Real.pi))
    (a b c : ℝ) (hab : a < b) (hbc : b < c)
    (hharm : ∀ p ∈ Set.Icc (a, 0) (c, 2 * Real.pi), laplace u p = 0)
    (n : ℤ) (hn : n ≠ 0)
    (hZero : coeff (boundaryTrace u hu hper a) n = 0) :
    ‖coeff (boundaryTrace u hu hper b) n‖ ≤
      Real.exp (-(frequency n * (c - b))) *
        ‖coeff (boundaryTrace u hu hper c) n‖ := by
  let omega : ℝ := frequency n
  let sb : ℝ := Real.sinh (omega * (b - a))
  let sc : ℝ := Real.sinh (omega * (c - a))
  have homega : 0 < omega := by
    have hn0 : frequency n ≠ 0 := by
      exact fun h => hn ((frequency_eq_zero n).mp h)
    exact lt_of_le_of_ne (frequency_nonneg n) (Ne.symm hn0)
  have hsb : 0 ≤ sb :=
    (Real.sinh_nonneg_iff).mpr
      (mul_nonneg homega.le (sub_pos.mpr hab).le)
  have hsc : 0 < sc :=
    (Real.sinh_pos_iff).mpr
      (mul_pos homega (sub_pos.mpr (hab.trans hbc)))
  have hArg : omega * (c - a) =
      omega * (b - a) + omega * (c - b) := by ring
  have hRatio : sb / sc ≤ Real.exp (-(omega * (c - b))) := by
    change Real.sinh (omega * (b - a)) /
      Real.sinh (omega * (c - a)) ≤ _
    rw [hArg]
    exact WentworthHarmonic.sinh_ratio_le_exp_negative_gap
      (omega * (b - a)) (omega * (c - b))
      (mul_nonneg homega.le (sub_pos.mpr hab).le)
      (mul_pos homega (sub_pos.mpr hbc))
  have hCoeff := harmonicCollar_coeff_interior_of_zero_inner
    u hu hper a b c hab hbc hharm n hn hZero
  rw [hCoeff, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (div_nonneg hsb hsc.le)]
  exact mul_le_mul_of_nonneg_right hRatio (norm_nonneg _)

/-- Twice-weighted Fourier coefficient estimate on an ACTUAL smooth
harmonic collar. This is the precise geometric high-mode
input for the H²→H¹ interpolation proof, with constant 4/(c-b)²
independent of the shrinking inner boundary width b-a. -/
theorem harmonicCollar_coeff_interior_second_norm_le_of_zero_inner
    (u : Plane → ℝ) (hu : ContDiff ℝ 2 u)
    (hper : ∀ t, Function.Periodic (fun θ => u (t, θ)) (2 * Real.pi))
    (a b c : ℝ) (hab : a < b) (hbc : b < c)
    (hharm : ∀ p ∈ Set.Icc (a, 0) (c, 2 * Real.pi), laplace u p = 0)
    (n : ℤ) (hn : n ≠ 0)
    (hZero : coeff (boundaryTrace u hu hper a) n = 0) :
    frequency n ^ 2 *
      ‖coeff (boundaryTrace u hu hper b) n‖ ≤
      (4 / (c - b) ^ 2) *
        ‖coeff (boundaryTrace u hu hper c) n‖ := by
  have hω : 0 ≤ frequency n := frequency_nonneg n
  have hDamp := harmonicCollar_coeff_interior_norm_le_of_zero_inner
    u hu hper a b c hab hbc hharm n hn hZero
  have hWeight :=
    WentworthHarmonic.frequency_sq_mul_exp_negative_le_four_inverse_gap_sq
      (frequency n) (c - b) hω (sub_pos.mpr hbc)
  calc
    frequency n ^ 2 *
        ‖coeff (boundaryTrace u hu hper b) n‖ ≤
      frequency n ^ 2 *
        (Real.exp (-(frequency n * (c - b))) *
          ‖coeff (boundaryTrace u hu hper c) n‖) :=
      mul_le_mul_of_nonneg_left hDamp (sq_nonneg _)
    _ = (frequency n ^ 2 *
        Real.exp (-(frequency n * (c - b)))) *
          ‖coeff (boundaryTrace u hu hper c) n‖ := by ring
    _ ≤ (4 / (c - b) ^ 2) *
          ‖coeff (boundaryTrace u hu hper c) n‖ :=
      mul_le_mul_of_nonneg_right hWeight (norm_nonneg _)

end ArithCoh.Archimedean.WentworthCollar
end
