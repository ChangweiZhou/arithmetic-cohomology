module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Faltings p.398--399: the reciprocal-volume integral

MINIMAL-IMPORT SUCCESSOR; ISOLATED, UNCOMPILED SOURCE CANDIDATE. No build or kernel audit was run.
The pointwise determinant-volume identity and determinant integral normalization
are explicit geometric predecessors. Neither the desired volume bound nor a
real number called a Green integral is an input. The actual Bochner integral
and its integrability are derived here. Almost-everywhere hypotheses retain the
exceptional locus rather than silently dividing by vanishing Green factors.

The pointwise premise is the denominator-cleared source equality
  V * W(P) = (pi^r/r!) * D(P) * v(P),
where D is the genuine squared evaluation-determinant norm and
W(P) = product_{i != j} G(P_i,P_j). For symmetric G this is the unordered
product SQUARED. The concrete original-geometry specialization is separate.
-/

set_option autoImplicit false
@[expose] public noncomputable section
open MeasureTheory Filter

namespace ArithCoh.Faltings.Calculus

/-- Exact normalization, including integrability of the reciprocal-residual
Green density. The determinant normalization is r!, so the factorial cancels
and the surviving prefactor in 1/V is pi^(-r). -/
theorem section3_reciprocalIntegral_of_evaluation
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (r : ℕ) (V : ℝ) (hV : 0 < V) (D v W : Ω → ℝ)
    (hD : Integrable D μ)
    (hDetIntegral : (∫ p, D p ∂μ) = (Nat.factorial r : ℝ))
    (hv : ∀ᵐ p ∂μ, v p ≠ 0)
    (hPointwise : ∀ᵐ p ∂μ,
      V * W p = (Real.pi ^ r / (Nat.factorial r : ℝ)) * D p * v p) :
    Integrable (fun p => (v p)⁻¹ * W p) μ ∧
      (∫ p, (v p)⁻¹ * W p ∂μ) = Real.pi ^ r / V ∧
      V⁻¹ = (Real.pi ^ r)⁻¹ * (∫ p, (v p)⁻¹ * W p ∂μ) := by
  have hV0 : V ≠ 0 := ne_of_gt hV
  have hF0 : (Nat.factorial r : ℝ) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have hPi0 : Real.pi ^ r ≠ 0 := pow_ne_zero r Real.pi_ne_zero
  have hDensity : (fun p => (v p)⁻¹ * W p) =ᵐ[μ]
      (fun p => ((Real.pi ^ r / (Nat.factorial r : ℝ)) / V) * D p) := by
    filter_upwards [hv, hPointwise] with p hvp hp
    apply mul_left_cancel₀ (mul_ne_zero hV0 hvp)
    calc
      (V * v p) * ((v p)⁻¹ * W p) = V * W p := by
        field_simp [hvp] <;> ring
      _ = (Real.pi ^ r / (Nat.factorial r : ℝ)) * D p * v p := hp
      _ = (V * v p) *
          (((Real.pi ^ r / (Nat.factorial r : ℝ)) / V) * D p) := by
        field_simp [hF0, hV0] <;> ring
  have hIntegrable : Integrable (fun p => (v p)⁻¹ * W p) μ :=
    (hD.const_mul _).congr hDensity.symm
  have hIntegral : (∫ p, (v p)⁻¹ * W p ∂μ) = Real.pi ^ r / V := by
    rw [integral_congr_ae hDensity, integral_const_mul, hDetIntegral]
    field_simp [hF0, hV0] <;> ring
  refine ⟨hIntegrable, hIntegral, ?_⟩
  rw [hIntegral]
  field_simp [hV0, hPi0] <;> ring

/-- A positive residual lower bound and an UPPER bound on the ordered Green
product give a LOWER bound on V. Probability normalization is explicit.
The proof consumes the actual integral identity above, never a target hvol. -/
theorem section3_volumeLower_of_evaluation
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    (r : ℕ) (V : ℝ) (hV : 0 < V) (D v W : Ω → ℝ)
    (hD : Integrable D μ)
    (hDetIntegral : (∫ p, D p ∂μ) = (Nat.factorial r : ℝ))
    (hPointwise : ∀ᵐ p ∂μ,
      V * W p = (Real.pi ^ r / (Nat.factorial r : ℝ)) * D p * v p)
    (c B : ℝ) (hc : 0 < c) (hB : 0 < B)
    (hResidual : ∀ᵐ p ∂μ, c ≤ v p)
    (hGreen : ∀ᵐ p ∂μ, W p ≤ B) :
    c * Real.pi ^ r / B ≤ V := by
  have hv : ∀ᵐ p ∂μ, v p ≠ 0 := hResidual.mono fun p hp =>
    ne_of_gt (lt_of_lt_of_le hc hp)
  obtain ⟨hIntegrable, hIntegral, _⟩ :=
    section3_reciprocalIntegral_of_evaluation μ r V hV D v W
      hD hDetIntegral hv hPointwise
  have hBound : ∀ᵐ p ∂μ, (v p)⁻¹ * W p ≤ B / c := by
    filter_upwards [hResidual, hGreen] with p hvp hWp
    have hvpos : 0 < v p := lt_of_lt_of_le hc hvp
    calc
      (v p)⁻¹ * W p = W p / v p := by ring
      _ ≤ B / v p := div_le_div_of_nonneg_right hWp hvpos.le
      _ ≤ B / c := div_le_div_of_nonneg_left hB.le hc hvp
  have hIntegralBound : (∫ p, (v p)⁻¹ * W p ∂μ) ≤ B / c := by
    simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono_ae hIntegrable (integrable_const (B / c)) hBound
  rw [hIntegral] at hIntegralBound
  have hCross : Real.pi ^ r * c ≤ B * V :=
    (div_le_div_iff₀ hV hc).mp hIntegralBound
  apply (div_le_iff₀ hB).mpr
  simpa only [mul_comm] using hCross

end ArithCoh.Faltings.Calculus
