module

public import RequestProject.Archimedean.WentworthHarmonicThreeCircleCoefficients

set_option autoImplicit false

/-!
# Actual harmonic three-circle H¹/H² coefficient smoothing

The previous original harmonic Wronskian interpolation expresses the
interior true signed-Haar Fourier coefficient as the sum of the
inner/outer data multiplied by two hyperbolic-sine weights.
This module combines those EXACT physical-circle coefficients with
the separately proved exponential smoothing estimates.

For every nonzero signed frequency omega=|n| and actual smooth
harmonic collar a<b<c:

 omega |u_n(b)| <= (b-a)^(-1)|u_n(a)|
                         + (c-b)^(-1)|u_n(c)|,

 omega² |u_n(b)| <= 4(b-a)^(-2)|u_n(a)|
                         + 4(c-b)^(-2)|u_n(c)|.

Both estimates retain the actual two-circle distances. The zero
mode is annihilated by either derivative, so the second bound
extends to all signed integers with no spurious mean-zero premise.

This is a genuine coefficient-level H² estimate, not yet a
uniform all-frequency H² bound for a family of original minimizers.
That requires control of the high Fourier tail at a moving inner
circle and its identification with the completed geometric trace.

No Lean compilation/kernel audit was performed.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthCollar

open WentworthCircle Set
open scoped ContDiff Topology

/-- First angular-derivative smoothing between all THREE original
physical circles, for both signs of every nonzero integer frequency. -/
theorem harmonicCollar_coeff_threeCircle_first_derivative_le
    (u : Plane → ℝ) (hu : ContDiff ℝ 2 u)
    (hper : ∀ t, Function.Periodic (fun θ => u (t, θ))
      (2 * Real.pi))
    (a b c : ℝ) (hab : a < b) (hbc : b < c)
    (hharm : ∀ p ∈ Set.Icc (a, 0) (c, 2 * Real.pi),
      laplace u p = 0)
    (n : ℤ) (hn : n ≠ 0) :
    frequency n * ‖coeff (boundaryTrace u hu hper b) n‖ ≤
      (1 / (b - a)) * ‖coeff (boundaryTrace u hu hper a) n‖ +
      (1 / (c - b)) * ‖coeff (boundaryTrace u hu hper c) n‖ := by
  let omega : ℝ := frequency n
  let ua : ℝ := ‖coeff (boundaryTrace u hu hper a) n‖
  let ub : ℝ := ‖coeff (boundaryTrace u hu hper b) n‖
  let uc : ℝ := ‖coeff (boundaryTrace u hu hper c) n‖
  have hw : 0 ≤ omega := frequency_nonneg n
  have hTr : ub ≤ Real.exp (-(omega * (b - a))) * ua +
      Real.exp (-(omega * (c - b))) * uc :=
    harmonicCollar_coeff_threeCircle_norm_le
      u hu hper a b c hab hbc hharm n hn
  have hA : omega * Real.exp (-(omega * (b - a))) ≤
      1 / (b - a) :=
    WentworthHarmonic.frequency_mul_exp_negative_le_inverse_gap
      omega (b - a) hw (sub_pos.mpr hab)
  have hC : omega * Real.exp (-(omega * (c - b))) ≤
      1 / (c - b) :=
    WentworthHarmonic.frequency_mul_exp_negative_le_inverse_gap
      omega (c - b) hw (sub_pos.mpr hbc)
  calc
    omega * ub ≤ omega *
        (Real.exp (-(omega * (b - a))) * ua +
          Real.exp (-(omega * (c - b))) * uc) :=
      mul_le_mul_of_nonneg_left hTr hw
    _ = (omega * Real.exp (-(omega * (b - a)))) * ua +
        (omega * Real.exp (-(omega * (c - b)))) * uc := by ring
    _ ≤ (1 / (b - a)) * ua + (1 / (c - b)) * uc :=
      add_le_add
        (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
        (mul_le_mul_of_nonneg_right hC (norm_nonneg _))

/-- TWO angular derivatives of a true signed physical-circle
harmonic Fourier mode are bounded by the L² coefficient values
at the inner and outer circles, with exact positive-width scales. -/
theorem harmonicCollar_coeff_threeCircle_second_derivative_le
    (u : Plane → ℝ) (hu : ContDiff ℝ 2 u)
    (hper : ∀ t, Function.Periodic (fun θ => u (t, θ))
      (2 * Real.pi))
    (a b c : ℝ) (hab : a < b) (hbc : b < c)
    (hharm : ∀ p ∈ Set.Icc (a, 0) (c, 2 * Real.pi),
      laplace u p = 0)
    (n : ℤ) (hn : n ≠ 0) :
    frequency n ^ 2 *
        ‖coeff (boundaryTrace u hu hper b) n‖ ≤
      (4 / (b - a) ^ 2) *
        ‖coeff (boundaryTrace u hu hper a) n‖ +
      (4 / (c - b) ^ 2) *
        ‖coeff (boundaryTrace u hu hper c) n‖ := by
  let omega : ℝ := frequency n
  let ua : ℝ := ‖coeff (boundaryTrace u hu hper a) n‖
  let ub : ℝ := ‖coeff (boundaryTrace u hu hper b) n‖
  let uc : ℝ := ‖coeff (boundaryTrace u hu hper c) n‖
  have hw : 0 ≤ omega := frequency_nonneg n
  have hTr : ub ≤ Real.exp (-(omega * (b - a))) * ua +
      Real.exp (-(omega * (c - b))) * uc :=
    harmonicCollar_coeff_threeCircle_norm_le
      u hu hper a b c hab hbc hharm n hn
  have hA : omega ^ 2 * Real.exp (-(omega * (b - a))) ≤
      4 / (b - a) ^ 2 :=
    WentworthHarmonic.frequency_sq_mul_exp_negative_le_four_inverse_gap_sq
      omega (b - a) hw (sub_pos.mpr hab)
  have hC : omega ^ 2 * Real.exp (-(omega * (c - b))) ≤
      4 / (c - b) ^ 2 :=
    WentworthHarmonic.frequency_sq_mul_exp_negative_le_four_inverse_gap_sq
      omega (c - b) hw (sub_pos.mpr hbc)
  calc
    omega ^ 2 * ub ≤ omega ^ 2 *
        (Real.exp (-(omega * (b - a))) * ua +
          Real.exp (-(omega * (c - b))) * uc) :=
      mul_le_mul_of_nonneg_left hTr (sq_nonneg omega)
    _ = (omega ^ 2 * Real.exp (-(omega * (b - a)))) * ua +
        (omega ^ 2 * Real.exp (-(omega * (c - b)))) * uc := by ring
    _ ≤ (4 / (b - a) ^ 2) * ua +
        (4 / (c - b) ^ 2) * uc :=
      add_le_add
        (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
        (mul_le_mul_of_nonneg_right hC (norm_nonneg _))

/-- Includes the actual constant Fourier mode: its weighted first-
and second-derivative coefficients vanish identically, so the
three-circle derivative bounds need NO mean-zero hypothesis. -/
theorem harmonicCollar_coeff_threeCircle_second_derivative_all
    (u : Plane → ℝ) (hu : ContDiff ℝ 2 u)
    (hper : ∀ t, Function.Periodic (fun θ => u (t, θ))
      (2 * Real.pi))
    (a b c : ℝ) (hab : a < b) (hbc : b < c)
    (hharm : ∀ p ∈ Set.Icc (a, 0) (c, 2 * Real.pi),
      laplace u p = 0)
    (n : ℤ) :
    frequency n ^ 2 *
        ‖coeff (boundaryTrace u hu hper b) n‖ ≤
      (4 / (b - a) ^ 2) *
        ‖coeff (boundaryTrace u hu hper a) n‖ +
      (4 / (c - b) ^ 2) *
        ‖coeff (boundaryTrace u hu hper c) n‖ := by
  by_cases hn : n = 0
  · subst n
    simp only [frequency_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0),
      zero_mul]
    positivity
  · exact harmonicCollar_coeff_threeCircle_second_derivative_le
      u hu hper a b c hab hbc hharm n hn

end ArithCoh.Archimedean.WentworthCollar
end
