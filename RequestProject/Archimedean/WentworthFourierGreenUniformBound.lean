module

public import RequestProject.Archimedean.WentworthFourierGreenGraph

set_option autoImplicit false

/-!
# Wentworth: uniform inverse estimates on the *actual* infinite Fourier graph

The checked source WentworthFourierGreenGraph constructs the all-time
two-sided inverse of the literal harmonic ODE continuation on real ℓ²,
assuming the exact weighted exterior Green-positive form.

This module closes the remaining quantitative point needed for the
Proposition 3.5 trace-ideal scheme: one inverse constant for ALL t>=0.
No norm-Q smallness, finite truncation, geometric DtN map, BFK
determinant or zeta-trace theorem is imported or postulated.

The operator inequality is:
  ‖U_t^{-1}‖ <= 2 from source Green coercivity,
  ‖S_t‖ <= 1 from genuine infinite ℓ² sums,
  A_t^{-1} = I - S_t U_t^{-1} S_t† Q (checked Woodbury),
so
  ‖A_t^{-1}‖ <= 1 + 2‖Q‖
and
  ‖E_t^{-1} g‖ <= (1 + 2‖Q‖) ‖g‖
for every inward time t>=0.

This is a quantitative theorem of the coefficient model conditional on
a genuine Green form, NOT a theorem about a geometrically realized
punctured Riemann surface.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthFourierGreen

open ArithCoh.Archimedean.WentworthHilbert
open ArithCoh.Archimedean.WentworthHarmonicQ
open ArithCoh.Archimedean.WentworthGreenHilbert
open InnerProductSpace ContinuousLinearMap

/-- Quantitative Lax-Milgram inverse: the actual Green-positive
symmetric Fourier operator has inverse norm <= 2 on complete ℓ².
Derived directly from the checked 1/2-coercivity. -/
theorem sqrtGreenHilbertEquiv_symm_norm_le_two
    (t : ℝ) (ht : 0 ≤ t) (Q : H →L[ℝ] H)
    (hGreen : GreenPositive Q) (g : H) :
    ‖(sqrtGreenHilbertEquiv t ht Q hGreen).symm g‖ ≤ 2 * ‖g‖ := by
  let E := sqrtGreenHilbertEquiv t ht Q hGreen
  let x : H := E.symm g
  have hU : symmetricConjugate (sqrtCLM t ht) Q x = g := by
    rw [← sqrtGreenHilbertEquiv_apply t ht Q hGreen x]
    exact E.apply_symm_apply g
  have hco := sqrtGreen_half_coercive t ht Q hGreen x
  rw [hU] at hco
  have hcs : ⟪g, x⟫_ℝ ≤ ‖g‖ * ‖x‖ := real_inner_le_norm g x
  change ‖x‖ ≤ 2 * ‖g‖
  by_cases hx : x = 0
  · simp [hx]
  · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    by_contra hh
    have hgt : 2 * ‖g‖ < ‖x‖ := lt_of_not_ge hh
    have hpos : 0 < (‖x‖ - 2 * ‖g‖) * ‖x‖ :=
      mul_pos (sub_pos.mpr hgt) hxpos
    nlinarith

/-- Operator-norm, not only pointwise, inverse estimate for the
actual Hilbert-space Lax-Milgram equivalence. -/
theorem sqrtGreenHilbertEquiv_symm_opNorm_le_two
    (t : ℝ) (ht : 0 ≤ t) (Q : H →L[ℝ] H)
    (hGreen : GreenPositive Q) :
    ‖(sqrtGreenHilbertEquiv t ht Q hGreen).symm.toContinuousLinearMap‖ ≤ 2 := by
  apply ((sqrtGreenHilbertEquiv t ht Q hGreen).symm.toContinuousLinearMap).
    opNorm_le_bound (by norm_num)
  intro g
  exact sqrtGreenHilbertEquiv_symm_norm_le_two t ht Q hGreen g

/-- The original nonsymmetric normalized inverse has a UNIFORM
bound independent of collar time, although Q may be large and
frequency mixing. Uses only existing completed source operators. -/
theorem greenNormalizedInverse_opNorm_le_uniform
    (t : ℝ) (ht : 0 ≤ t) (Q : H →L[ℝ] H)
    (hGreen : GreenPositive Q) :
    ‖greenNormalizedInverse t ht Q hGreen‖ ≤ 1 + 2 * ‖Q‖ := by
  let S : H →L[ℝ] H := sqrtCLM t ht
  let E := sqrtGreenHilbertEquiv t ht Q hGreen
  let Z : H →L[ℝ] H := E.symm.toContinuousLinearMap
  let Y : H →L[ℝ] H := S.adjoint.comp Q
  have hS : ‖S‖ ≤ 1 := sqrtCLM_norm_le_one t ht
  have hZ : ‖Z‖ ≤ 2 := sqrtGreenHilbertEquiv_symm_opNorm_le_two t ht Q hGreen
  have hY : ‖Y‖ ≤ ‖Q‖ := by
    change ‖S.adjoint.comp Q‖ ≤ ‖Q‖
    rw [show S.adjoint = S from sqrtCLM_self_adjoint t ht]
    calc
      ‖S.comp Q‖ ≤ ‖S‖ * ‖Q‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * ‖Q‖ := mul_le_mul_of_nonneg_right hS (norm_nonneg Q)
      _ = ‖Q‖ := one_mul _
  have hSZ : ‖S.comp Z‖ ≤ 2 := by
    calc
      ‖S.comp Z‖ ≤ ‖S‖ * ‖Z‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * ‖Z‖ := mul_le_mul_of_nonneg_right hS (norm_nonneg Z)
      _ ≤ 1 * 2 := mul_le_mul_of_nonneg_left hZ (by norm_num)
      _ = 2 := by norm_num
  have hProd : ‖(S.comp Z).comp Y‖ ≤ 2 * ‖Q‖ := by
    calc
      ‖(S.comp Z).comp Y‖ ≤ ‖S.comp Z‖ * ‖Y‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 2 * ‖Y‖ := mul_le_mul_of_nonneg_right hSZ (norm_nonneg Y)
      _ ≤ 2 * ‖Q‖ := mul_le_mul_of_nonneg_left hY (by norm_num)
  have hOne : ‖(1 : H →L[ℝ] H)‖ ≤ 1 := by
    apply (1 : H →L[ℝ] H).opNorm_le_bound (by norm_num)
    intro g
    simp
  change ‖(1 : H →L[ℝ] H) - (S.comp Z).comp Y‖ ≤
    1 + 2 * ‖Q‖
  calc
    _ ≤ ‖(1 : H →L[ℝ] H)‖ + ‖(S.comp Z).comp Y‖ :=
      norm_sub_le _ _
    _ ≤ 1 + 2 * ‖Q‖ := add_le_add hOne hProd

/-- Uniform actual harmonic inverse on the honest weighted graph
domain: the bound is global in t and does not require the trace to
be representable by a bounded forward map on all ℓ². -/
theorem greenHarmonicInverse_norm_le_uniform
    (t : ℝ) (ht : 0 ≤ t) (Q : H →L[ℝ] H)
    (hGreen : GreenPositive Q) (g : H) :
    ‖greenHarmonicInverse t ht Q hGreen g‖ ≤
      (1 + 2 * ‖Q‖) * ‖g‖ := by
  change ‖greenNormalizedInverse t ht Q hGreen (outwardHilbert t ht g)‖ ≤
    (1 + 2 * ‖Q‖) * ‖g‖
  calc
    _ ≤ ‖greenNormalizedInverse t ht Q hGreen‖ *
        ‖outwardHilbert t ht g‖ :=
      (greenNormalizedInverse t ht Q hGreen).le_opNorm _
    _ ≤ (1 + 2 * ‖Q‖) * ‖outwardHilbert t ht g‖ :=
      mul_le_mul_of_nonneg_right
        (greenNormalizedInverse_opNorm_le_uniform t ht Q hGreen)
        (norm_nonneg _)
    _ ≤ (1 + 2 * ‖Q‖) * ‖g‖ :=
      mul_le_mul_of_nonneg_left (outwardHilbert_norm_le t ht g)
        (by positivity)

end ArithCoh.Archimedean.WentworthFourierGreen

end
