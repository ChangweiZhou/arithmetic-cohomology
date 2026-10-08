import RequestProject.Parshin.PrymRothSlope.Proximity
import RequestProject.Parshin.Atlas.Roth
import RequestProject.Parshin.PrymFixedModelRealization.CompactRational
import RequestProject.Parshin.PrymDoubleConic.PolynomialCertificates
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Individual-root approximation inputs in radial height

The irrational-root statement consumes the existing `Atlas.RothTheorem`
proposition as an explicit hypothesis. It does not prove Roth or add an
axiom. In contrast, rational-root denominator bounds and nonreal-root
imaginary-part bounds are elementary unconditional theorems here.

The height uses the actual primitive numerator and positive denominator of
a rational number. Bounded affine charts allow conversion to normalized
factors using fixed constants. A global projective metric/factorization
realization remains a separate input to `Proximity.lean`.
-/

set_option autoImplicit false
noncomputable section

namespace ArithCoh.Parshin.PrymRothSlope

def rationalRadialLength (q : ℚ) : ℝ :=
  PrymFixedModelRealization.radialLength (q.num : ℝ) (q.den : ℝ)

def rationalRadialHeight (q : ℚ) : ℝ := Real.log (rationalRadialLength q)

theorem rational_denominator_pos (q : ℚ) : 0 < (q.den : ℝ) := by
  exact_mod_cast q.den_pos

theorem denominator_le_rationalRadialLength (q : ℚ) :
    (q.den : ℝ) ≤ rationalRadialLength q := by
  have h := (PrymFixedModelRealization.radialLength_maximum_bounds
    (q.num : ℝ) (q.den : ℝ)).1
  have hl : (q.den : ℝ) ≤ max |(q.num : ℝ)| |(q.den : ℝ)| := by
    simpa only [abs_of_pos (rational_denominator_pos q)] using
      (le_max_right |(q.num : ℝ)| |(q.den : ℝ)|)
  exact hl.trans h

theorem one_le_rationalRadialLength (q : ℚ) : 1 ≤ rationalRadialLength q := by
  have h : (1 : ℝ) ≤ (q.den : ℝ) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr q.den_ne_zero)
  exact h.trans (denominator_le_rationalRadialLength q)

theorem rationalRadialLength_pos (q : ℚ) : 0 < rationalRadialLength q :=
  zero_lt_one.trans_le (one_le_rationalRadialLength q)

theorem rationalRadialHeight_nonneg (q : ℚ) : 0 ≤ rationalRadialHeight q :=
  Real.log_nonneg (one_le_rationalRadialLength q)

theorem log_denominator_le_rationalRadialHeight (q : ℚ) :
    Real.log (q.den : ℝ) ≤ rationalRadialHeight q :=
  Real.log_le_log (rational_denominator_pos q) (denominator_le_rationalRadialLength q)

theorem exp_neg_rationalRadialHeight (q : ℚ) :
    Real.exp (-rationalRadialHeight q) = (rationalRadialLength q)⁻¹ := by
  rw [rationalRadialHeight, Real.exp_neg, Real.exp_log (rationalRadialLength_pos q)]

/-- Passing from denominator height to radial height preserves the Roth
exponent and its positive constant. No bounded chart is needed for the
unnormalized affine distance. -/
theorem irrational_root_radial_approximation (hRoth : Atlas.RothTheorem)
    {α ε : ℝ} (hIrrational : Irrational α) (hAlgebraic : IsAlgebraic ℚ α)
    (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ q : ℚ,
      c * Real.exp (-((2 + ε) * rationalRadialHeight q)) ≤ |(q : ℝ) - α| := by
  obtain ⟨c, hc, hApprox⟩ := hRoth α hIrrational hAlgebraic ε hε
  refine ⟨c, hc, ?_⟩
  intro q
  have hExp : Real.exp (-((2 + ε) * rationalRadialHeight q)) ≤
      (q.den : ℝ) ^ (-(2 + ε)) := by
    rw [Real.rpow_def_of_pos (rational_denominator_pos q)]
    apply Real.exp_le_exp.mpr
    have hd := log_denominator_le_rationalRadialHeight q
    nlinarith
  exact (mul_le_mul_of_nonneg_left hExp hc.le).trans (hApprox q)

/-- The elementary lower bound for a nonzero rational number. -/
theorem nonzero_rational_abs_lower_bound {q : ℚ} (hq : q ≠ 0) :
    1 / (q.den : ℝ) ≤ |(q : ℝ)| := by
  have hn : (1 : ℝ) ≤ |(q.num : ℝ)| := by
    exact_mod_cast Int.one_le_abs (Rat.num_ne_zero.mpr hq)
  rw [Rat.cast_def, abs_div, abs_of_pos (rational_denominator_pos q)]
  exact div_le_div_of_nonneg_right hn (rational_denominator_pos q).le

/-- Rational roots give exponent one before any weakening to a common
exponent `2 + ε`. The excluded equality is exactly the zero-section case. -/
theorem rational_root_denominator_lower_bound {q α : ℚ} (hq : q ≠ α) :
    1 / ((q.den : ℝ) * (α.den : ℝ)) ≤ |(q : ℝ) - (α : ℝ)| := by
  have hd : ((q - α).den : ℝ) ≤ (q.den : ℝ) * (α.den : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (Nat.mul_pos q.den_pos α.den_pos)
      (Rat.sub_den_dvd q α)
  have hInv : 1 / ((q.den : ℝ) * (α.den : ℝ)) ≤ 1 / ((q - α).den : ℝ) :=
    one_div_le_one_div_of_le (rational_denominator_pos (q - α)) hd
  have hAbs := nonzero_rational_abs_lower_bound (sub_ne_zero.mpr hq)
  simpa only [Rat.cast_sub] using hInv.trans hAbs

theorem rational_root_radial_approximation {q α : ℚ} (hq : q ≠ α) :
    (α.den : ℝ)⁻¹ * Real.exp (-rationalRadialHeight q) ≤
      |(q : ℝ) - (α : ℝ)| := by
  rw [exp_neg_rationalRadialHeight]
  have hInv : (rationalRadialLength q)⁻¹ ≤ (q.den : ℝ)⁻¹ :=
    (inv_le_inv₀ (rationalRadialLength_pos q) (rational_denominator_pos q)).mpr
      (denominator_le_rationalRadialLength q)
  calc
    (α.den : ℝ)⁻¹ * (rationalRadialLength q)⁻¹ ≤
        (α.den : ℝ)⁻¹ * (q.den : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_left hInv (inv_pos.mpr (rational_denominator_pos α)).le
    _ = 1 / ((q.den : ℝ) * (α.den : ℝ)) := by ring
    _ ≤ _ := rational_root_denominator_lower_bound hq

/-- All rational roots can share any exponent at least one with the
irrational-root factors. -/
theorem rational_root_common_exponent {q α : ℚ} {κ : ℝ}
    (hq : q ≠ α) (hκ : 1 ≤ κ) :
    (α.den : ℝ)⁻¹ * Real.exp (-(κ * rationalRadialHeight q)) ≤
      |(q : ℝ) - (α : ℝ)| := by
  have hExp : Real.exp (-(κ * rationalRadialHeight q)) ≤
      Real.exp (-rationalRadialHeight q) := by
    apply Real.exp_le_exp.mpr
    nlinarith [rationalRadialHeight_nonneg q]
  exact (mul_le_mul_of_nonneg_left hExp
    (inv_pos.mpr (rational_denominator_pos α)).le).trans
    (rational_root_radial_approximation hq)

/-- A nonreal complex root cannot be approached by real parameters. -/
theorem nonreal_root_distance_lower_bound (x : ℝ) (α : ℂ) :
    |α.im| ≤ ‖(x : ℂ) - α‖ := by
  simpa using Complex.abs_im_le_norm ((x : ℂ) - α)

theorem nonreal_root_radial_approximation {α : ℂ} (hNonreal : α.im ≠ 0)
    {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ c : ℝ, 0 < c ∧ ∀ q : ℚ,
      c * Real.exp (-(κ * rationalRadialHeight q)) ≤ ‖(q : ℂ) - α‖ := by
  refine ⟨|α.im|, abs_pos.mpr hNonreal, ?_⟩
  intro q
  have he : Real.exp (-(κ * rationalRadialHeight q)) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact neg_nonpos.mpr (mul_nonneg hκ (rationalRadialHeight_nonneg q))
  exact (mul_le_of_le_one_right (abs_nonneg α.im) he).trans
    (by simpa only [Complex.ofReal_ratCast] using
      nonreal_root_distance_lower_bound (q : ℝ) α)

/-- The deterministic bounded-chart normalization step. The positive
constant `M` is a chart-dependent upper bound for the normalization factor,
and can include the fixed root norm. -/
theorem normalize_approximation_factor {d normalization c M H κ : ℝ}
    (hc : 0 < c) (hM : 0 < M) (hNormalization : 0 < normalization)
    (hUpper : normalization ≤ M)
    (hApprox : c * Real.exp (-(κ * H)) ≤ d) :
    (c / M) * Real.exp (-(κ * H)) ≤ d / normalization := by
  have hd : 0 ≤ d := (mul_pos hc (Real.exp_pos (-(κ * H)))).le.trans hApprox
  calc
    (c / M) * Real.exp (-(κ * H)) = (c * Real.exp (-(κ * H))) / M := by ring
    _ ≤ d / M := div_le_div_of_nonneg_right hApprox hM.le
    _ ≤ d / normalization := div_le_div_of_nonneg_left hd hNormalization hUpper

/-- Actual affine radial normalization is uniformly bounded on a bounded
real chart; this is not an assumed final proximity estimate. -/
theorem affine_radial_normalization_bound {x B : ℝ} (hx : |x| ≤ B) :
    PrymFixedModelRealization.radialLength x 1 ≤ Real.sqrt (B ^ 2 + 1) := by
  unfold PrymFixedModelRealization.radialLength
  apply Real.sqrt_le_sqrt
  have hB : 0 ≤ B := (abs_nonneg x).trans hx
  have hsq : x ^ 2 ≤ B ^ 2 := by nlinarith [sq_abs x, abs_nonneg x]
  nlinarith

/-- The explicit rational coefficient polynomial is the actual scalar
boundary polynomial after base change. -/
theorem actual_boundary_polynomial_map {K : Type} [Field K] [CharZero K]
    [Algebra ℚ K] :
    (PrymDoubleConic.Certificates.boundaryPolynomial (K := ℚ)).map
      (algebraMap ℚ K) = PrymDoubleConic.Certificates.boundaryPolynomial (K := K) := by
  norm_num [PrymDoubleConic.Certificates.boundaryPolynomial,
    PrymDoubleConic.Certificates.pPolynomial, Polynomial.map_comp]

/-- Algebraicity of every actual scalar root follows from the explicit
nonzero rational polynomial, without an extra algebraicity premise. -/
theorem actual_boundary_root_algebraic {K : Type} [Field K] [CharZero K]
    [Algebra ℚ K] {α : K}
    (hRoot : (PrymDoubleConic.Certificates.boundaryPolynomial (K := K)).eval α = 0) :
    IsAlgebraic ℚ α := by
  refine ⟨PrymDoubleConic.Certificates.boundaryPolynomial (K := ℚ), ?_, ?_⟩
  · intro hZero
    have hDegree := PrymDoubleConic.Certificates.boundaryPolynomial_natDegree (K := ℚ)
    rw [hZero, Polynomial.natDegree_zero] at hDegree
    norm_num at hDegree
  · rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map,
      actual_boundary_polynomial_map]
    exact hRoot

theorem irrational_actual_boundary_root_radial_approximation
    (hRoth : Atlas.RothTheorem) {α ε : ℝ}
    (hRoot : (PrymDoubleConic.Certificates.boundaryPolynomial (K := ℝ)).eval α = 0)
    (hIrrational : Irrational α) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ q : ℚ,
      c * Real.exp (-((2 + ε) * rationalRadialHeight q)) ≤ |(q : ℝ) - α| :=
  irrational_root_radial_approximation hRoth hIrrational
    (actual_boundary_root_algebraic hRoot) hε

/-- The actual polynomial's 26 complex roots are a reduced finite root set;
this statement reuses the independently verified algebraic certificate. -/
theorem actual_boundary_complex_roots_card :
    Fintype.card ((PrymDoubleConic.Certificates.boundaryPolynomial
      (K := ℂ)).rootSet ℂ) = 26 :=
  PrymDoubleConic.Certificates.boundaryPolynomial_rootSet_card

theorem actual_boundary_complex_roots_separable :
    (PrymDoubleConic.Certificates.boundaryPolynomial (K := ℂ)).Separable :=
  PrymDoubleConic.Certificates.boundaryPolynomial_separable

end ArithCoh.Parshin.PrymRothSlope
