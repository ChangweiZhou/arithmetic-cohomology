import FaltingsRRHaarChi
import RequestProject.Faltings.Calculus.P1NaiveVolumeRemark
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # R01–R04: Arakelov's naive volume normalization and the ℙ¹ remark (lane F, M12)

Faltings p. 406 (Remark after Theorem 3): Arakelov proposed to normalize the Haar measure on
`Γ(X_v, L_v)` so that `{f : ∫ log‖f‖ dμ_v ≤ 0}` has volume 1. On `ℙ¹` with `O(n·∞)` over a
totally complex `K` the covolume is `((n!)^n (n+1) / ((2π)^{n+1} ∏_{i<n} (i!)²))^{[K:ℚ]/2}`,
whose logarithm is not quadratic in `n`, so this normalization gives no Riemann–Roch.

* **R01** `actualRRNaiveCovolume Λ μ B = covol(Λ, μ) / μ(B)`: the covolume for the Haar measure
  normalized so that the log-norm body `B = actualRRLogNormBody ℓ = {ℓ ≤ 0}` has volume one;
  `actualRRNaiveCovolume_smul` (independent of the Haar measure),
  `actualRRNaiveCovolume_pi` (on `∏_v Γ(X_v, L_v)` with `B = ∏_v B_v` it is the per-place
  normalization `covol / ∏_v μ_v(B_v)`, as in the paper), `actualRRNaiveChi = −log` of it.
* **R02** isolated as the Prop `ActualRRP1NaiveFormula` (the evaluation of the naive covolume of
  `O(n∞)` on `ℙ¹_{O_K}`; blocked, see its docstring).
* **R03** `actualRRP1NaiveExpression_log_not_quadratic`: the logarithm of the printed expression
  is not a quadratic polynomial in `n` (via the built `p1_naive_four_sample_log_nonquadratic`,
  third multiplicative difference `80/81`).
* **R04** `actualRRP1_naiveChi_not_quadratic`: under R02, the naive `χ(O(n∞)) = −log covol` is not
  quadratic in `n`, so no quadratic Riemann–Roch holds for the naive normalization.
-/
noncomputable section
set_option autoImplicit false
open MeasureTheory Module NumberField
open scoped BigOperators

namespace ArithCoh.Faltings.RR

/-! ### R01: the naive normalization -/

section Naive
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The log-norm body `{f : ℓ f ≤ 0}` of a log-norm functional `ℓ f = ∫ log ‖f‖ dμ_v`. -/
def actualRRLogNormBody (ℓ : E → ℝ) : Set E := {x | ℓ x ≤ 0}

/-- **R01.** The naive covolume: the covolume of `Λ` for the Haar measure normalized so that the
body `B` has volume one. -/
def actualRRNaiveCovolume (Λ : Submodule ℤ E) (μ : Measure E) (B : Set E) : ℝ :=
  ZLattice.covolume Λ μ / μ.real B

/-- The naive Euler characteristic `−log(naive covolume)` (for `H¹ = 0`, no torsion). -/
def actualRRNaiveChi (Λ : Submodule ℤ E) (μ : Measure E) (B : Set E) : ℝ :=
  -Real.log (actualRRNaiveCovolume Λ μ B)

variable (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]

/-- The naive covolume does not depend on the Haar measure. -/
theorem actualRRNaiveCovolume_smul (B : Set E) (a : ℝ) (ha : 0 < a) :
    actualRRNaiveCovolume Λ (ENNReal.ofReal a • μ) B = actualRRNaiveCovolume Λ μ B := by
  rw [actualRRNaiveCovolume, actualRRNaiveCovolume,
    actualRRCovolume_mixedHaar_smul _ _ _ ha, measureReal_ennreal_smul_apply,
    ENNReal.toReal_ofReal ha.le, mul_div_mul_left _ _ ha.ne']

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [DiscreteTopology Λ]
  [IsZLattice ℝ Λ] [Measure.IsAddHaarMeasure μ] in
/-- With the normalization the body has volume one, so the naive covolume is the covolume. -/
theorem actualRRNaiveCovolume_normalized (B : Set E) (hB : 0 < μ.real B) :
    actualRRNaiveCovolume Λ (ENNReal.ofReal (μ.real B)⁻¹ • μ) B =
      ZLattice.covolume Λ (ENNReal.ofReal (μ.real B)⁻¹ • μ) := by
  rw [actualRRNaiveCovolume, measureReal_ennreal_smul_apply,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hB.le), inv_mul_cancel₀ hB.ne', div_one]

end Naive

/-- **R01, per place.** On `∏_v Γ(X_v, L_v)` with the product Haar measure and the product body
`∏_v B_v`, the naive covolume is `covol / ∏_v μ_v(B_v)`: normalizing the product is the same as
normalizing each place. -/
theorem actualRRNaiveCovolume_pi {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ v, NormedAddCommGroup (E v)] [∀ v, NormedSpace ℝ (E v)] [∀ v, MeasurableSpace (E v)]
    (Λ : Submodule ℤ (∀ v, E v)) (μ : ∀ v, Measure (E v)) [∀ v, SigmaFinite (μ v)]
    (B : ∀ v, Set (E v)) :
    actualRRNaiveCovolume Λ (Measure.pi μ) (Set.pi Set.univ B) =
      ZLattice.covolume Λ (Measure.pi μ) / ∏ v, (μ v).real (B v) := by
  rw [actualRRNaiveCovolume, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  rfl

/-! ### R02: the ℙ¹ evaluation (isolated) -/

/-- The printed expression `((n!)^n (n+1) / ((2π)^{n+1} ∏_{i<n} (i!)²))^{[K:ℚ]/2}`. -/
def actualRRP1NaiveExpression (d n : ℕ) : ℝ :=
  (ArithCoh.Faltings.Calculus.p1NaiveFactor n / (2 * Real.pi) ^ (n + 1)) ^ ((d : ℝ) / 2)

/-- **R02, isolated.** `naiveCovol n` (the naive covolume of `H⁰(ℙ¹_{O_K}, O(n·∞))`, `K` totally
complex) is the printed expression.

Blocked: the realization of `H⁰(ℙ¹, O(n))` with its archimedean metrics (Arakelov's metric on
`O(∞)`), the log-norm functional `f ↦ ∫ log‖f‖ dμ` on polynomials of degree `≤ n`, and the
volume of its unit body (a Mahler-measure star body volume) are not in the tree. -/
def ActualRRP1NaiveFormula (K : Type*) [Field K] [NumberField K] (naiveCovol : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, naiveCovol n = actualRRP1NaiveExpression (Module.finrank ℚ K) n

/-! ### R03: the logarithm is not quadratic -/

theorem actualRRP1NaiveFactor_pos (n : ℕ) : 0 < ArithCoh.Faltings.Calculus.p1NaiveFactor n := by
  unfold ArithCoh.Faltings.Calculus.p1NaiveFactor
  apply div_pos
  · apply mul_pos
    · exact pow_pos (by exact_mod_cast Nat.factorial_pos n) n
    · positivity
  · exact Finset.prod_pos (fun i _ => pow_pos (by exact_mod_cast Nat.factorial_pos i) 2)

theorem actualRRP1NaiveExpression_log (d n : ℕ) :
    Real.log (actualRRP1NaiveExpression d n) =
      ((d : ℝ) / 2) * (Real.log (ArithCoh.Faltings.Calculus.p1NaiveFactor n) -
        ((n : ℝ) + 1) * Real.log (2 * Real.pi)) := by
  have h2π : 0 < 2 * Real.pi := by positivity
  rw [actualRRP1NaiveExpression, Real.log_rpow (div_pos (actualRRP1NaiveFactor_pos n)
    (pow_pos h2π _)), Real.log_div (actualRRP1NaiveFactor_pos n).ne' (pow_pos h2π _).ne',
    Real.log_pow]
  push_cast
  ring

/-- **R03.** For `[K:ℚ] > 0`, `n ↦ log(expression)` is not a quadratic polynomial in `n`. -/
theorem actualRRP1NaiveExpression_log_not_quadratic (d : ℕ) (hd : 0 < d) :
    ¬ ∃ a b c : ℝ, ∀ n : ℕ,
      Real.log (actualRRP1NaiveExpression d n) = a * n ^ 2 + b * n + c := by
  rintro ⟨a, b, c, h⟩
  apply ArithCoh.Faltings.Calculus.p1_naive_four_sample_log_nonquadratic ((d : ℝ) / 2)
    (Real.log (2 * Real.pi)) (by positivity)
  refine ⟨a, b, c, ?_, ?_, ?_, ?_⟩
  · have := h 1
    rw [actualRRP1NaiveExpression_log, ArithCoh.Faltings.Calculus.p1NaiveFactor_one] at this
    push_cast at this; linarith
  · have := h 2
    rw [actualRRP1NaiveExpression_log, ArithCoh.Faltings.Calculus.p1NaiveFactor_two] at this
    push_cast at this; linarith
  · have := h 3
    rw [actualRRP1NaiveExpression_log, ArithCoh.Faltings.Calculus.p1NaiveFactor_three] at this
    push_cast at this; linarith
  · have := h 4
    rw [actualRRP1NaiveExpression_log, ArithCoh.Faltings.Calculus.p1NaiveFactor_four] at this
    push_cast at this; linarith

/-! ### R04: no quadratic RR for the naive normalization -/

/-- **R04** (conditional on R02). If the naive covolumes of `O(n·∞)` on `ℙ¹_{O_K}` are given by
the printed formula, then the naive `χ(O(n∞)) = −log covol` is not a quadratic polynomial in `n`;
in particular no formula `χ = ½(L, L − ω) + χ(O)` (quadratic in `n`) holds for it. -/
theorem actualRRP1_naiveChi_not_quadratic (K : Type*) [Field K] [NumberField K]
    (naiveCovol : ℕ → ℝ) (hR02 : ActualRRP1NaiveFormula K naiveCovol) :
    ¬ ∃ a b c : ℝ, ∀ n : ℕ, -Real.log (naiveCovol n) = a * n ^ 2 + b * n + c := by
  rintro ⟨a, b, c, h⟩
  apply actualRRP1NaiveExpression_log_not_quadratic (Module.finrank ℚ K) Module.finrank_pos
  refine ⟨-a, -b, -c, fun n => ?_⟩
  have := h n
  rw [hR02 n] at this
  linarith

end ArithCoh.Faltings.RR
