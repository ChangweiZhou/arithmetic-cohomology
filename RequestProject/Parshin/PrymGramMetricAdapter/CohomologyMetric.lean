import RequestProject.Parshin.PrymGramMetricAdapter.DeterminantNorm
import RequestProject.Parshin.PrymGramMetricAdapter.BasisGram
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
set_option autoImplicit false
noncomputable section
open scoped ComplexOrder
namespace ArithCoh.Parshin.PrymGramMetricAdapter

/-- Unsquared determinant-of-cohomology frame norm, retaining actual H1 Gram. -/
def cohomologyGramNorm {ι₀ ι₁ : Type*} [Fintype ι₀] [DecidableEq ι₀]
    [Fintype ι₁] [DecidableEq ι₁] (G₀ : Matrix ι₀ ι₀ ℂ) (G₁ : Matrix ι₁ ι₁ ℂ) : ℝ :=
  PrymSeparating.gramDeterminantNorm G₀/PrymSeparating.gramDeterminantNorm G₁

def cohomologyGramLog {ι₀ ι₁ : Type*} [Fintype ι₀] [DecidableEq ι₀]
    [Fintype ι₁] [DecidableEq ι₁] (G₀ : Matrix ι₀ ι₀ ℂ) (G₁ : Matrix ι₁ ι₁ ℂ) : ℝ :=
  Real.log (cohomologyGramNorm G₀ G₁)

theorem cohomology_gram_norm_pos {ι₀ ι₁ : Type*} [Fintype ι₀] [DecidableEq ι₀]
    [Fintype ι₁] [DecidableEq ι₁] {G₀ : Matrix ι₀ ι₀ ℂ} {G₁ : Matrix ι₁ ι₁ ℂ}
    (h₀ : G₀.PosDef) (h₁ : G₁.PosDef) : 0<cohomologyGramNorm G₀ G₁ := by
  have h₀r : 0 < G₀.det.re := (RCLike.pos_iff.mp h₀.det_pos).1
  have h₁r : 0 < G₁.det.re := (RCLike.pos_iff.mp h₁.det_pos).1
  exact div_pos (Real.sqrt_pos.mpr h₀r) (Real.sqrt_pos.mpr h₁r)

/-- The determinant convention is derived from the measured Gram quotient. -/
theorem cohomology_gram_log_formula {ι₀ ι₁ : Type*} [Fintype ι₀] [DecidableEq ι₀]
    [Fintype ι₁] [DecidableEq ι₁] {G₀ : Matrix ι₀ ι₀ ℂ} {G₁ : Matrix ι₁ ι₁ ℂ}
    (h₀ : G₀.PosDef) (h₁ : G₁.PosDef) :
    cohomologyGramLog G₀ G₁=(1/2)*Real.log G₀.det.re-(1/2)*Real.log G₁.det.re := by
  have h₀r : 0 < G₀.det.re := (RCLike.pos_iff.mp h₀.det_pos).1
  have h₁r : 0 < G₁.det.re := (RCLike.pos_iff.mp h₁.det_pos).1
  unfold cohomologyGramLog cohomologyGramNorm PrymSeparating.gramDeterminantNorm
  rw [Real.log_div (Real.sqrt_pos.mpr h₀r).ne' (Real.sqrt_pos.mpr h₁r).ne',
    Real.log_sqrt h₀r.le,Real.log_sqrt h₁r.le]
  ring

/-- Positive Gram inputs recover the measured norm from its logarithmic metric. -/
theorem cohomology_gram_exp_log {ι₀ ι₁ : Type*} [Fintype ι₀] [DecidableEq ι₀]
    [Fintype ι₁] [DecidableEq ι₁] {G₀ : Matrix ι₀ ι₀ ℂ} {G₁ : Matrix ι₁ ι₁ ℂ}
    (h₀ : G₀.PosDef) (h₁ : G₁.PosDef) :
    Real.exp (cohomologyGramLog G₀ G₁) = cohomologyGramNorm G₀ G₁ :=
  Real.exp_log (cohomology_gram_norm_pos h₀ h₁)

/-- Only genuinely zero-dimensional H1 drops from the norm automatically. -/
theorem nonspecial_gram_norm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G₀ : Matrix ι ι ℂ) (G₁ : Matrix (Fin 0) (Fin 0) ℂ) :
    cohomologyGramNorm G₀ G₁=PrymSeparating.gramDeterminantNorm G₀ := by
  simp [cohomologyGramNorm,PrymSeparating.gramDeterminantNorm,Matrix.det_fin_zero]

/-- A normalized trace Gram has to be supplied to replace nonzero H1 by a unit. -/
theorem trace_unit_gram_norm {ι₀ ι₁ : Type*} [Fintype ι₀] [DecidableEq ι₀]
    [Fintype ι₁] [DecidableEq ι₁] (G₀ : Matrix ι₀ ι₀ ℂ) (G₁ : Matrix ι₁ ι₁ ℂ)
    (htrace : G₁.det.re=1) :
    cohomologyGramNorm G₀ G₁=PrymSeparating.gramDeterminantNorm G₀ := by
  simp [cohomologyGramNorm,PrymSeparating.gramDeterminantNorm,htrace]


/-- General full-matrix change of cohomology frames; H1 is in the denominator. -/
theorem cohomology_gram_norm_congruence {ι₀ ι₁ : Type*}
    [Fintype ι₀] [DecidableEq ι₀] [Fintype ι₁] [DecidableEq ι₁]
    (G₀ U₀ : Matrix ι₀ ι₀ ℂ) (G₁ U₁ : Matrix ι₁ ι₁ ℂ) :
    cohomologyGramNorm (basisCongruence G₀ U₀) (basisCongruence G₁ U₁) =
      ‖U₀.det / U₁.det‖ * cohomologyGramNorm G₀ G₁ := by
  change determinantNorm (basisCongruence G₀ U₀) /
    determinantNorm (basisCongruence G₁ U₁) = _
  rw [determinantNorm_congruence, determinantNorm_congruence, norm_div]
  unfold cohomologyGramNorm determinantNorm
  ring

/-- Unsquared determinant-of-cohomology log norm transforms by the determinant ratio. -/
theorem cohomology_gram_log_congruence {ι₀ ι₁ : Type*}
    [Fintype ι₀] [DecidableEq ι₀] [Fintype ι₁] [DecidableEq ι₁]
    {G₀ : Matrix ι₀ ι₀ ℂ} {G₁ : Matrix ι₁ ι₁ ℂ}
    (h₀ : G₀.PosDef) (h₁ : G₁.PosDef)
    (U₀ : Matrix ι₀ ι₀ ℂ) (U₁ : Matrix ι₁ ι₁ ℂ)
    (hU₀ : U₀.det ≠ 0) (hU₁ : U₁.det ≠ 0) :
    cohomologyGramLog (basisCongruence G₀ U₀) (basisCongruence G₁ U₁) =
      cohomologyGramLog G₀ G₁ + Real.log ‖U₀.det / U₁.det‖ := by
  unfold cohomologyGramLog
  rw [cohomology_gram_norm_congruence,
    Real.log_mul (norm_ne_zero_iff.mpr (div_ne_zero hU₀ hU₁))
      (cohomology_gram_norm_pos h₀ h₁).ne']
  ring

/-- This shift uses the actual number-field embedding and the measured determinant ratio. -/
theorem cohomology_gram_log_embedding_congruence {K : Type*} [Field K] [NumberField K]
    {ι₀ ι₁ : Type*} [Fintype ι₀] [DecidableEq ι₀] [Fintype ι₁] [DecidableEq ι₁]
    (w : NumberField.InfinitePlace K) {c : K}
    {G₀ : Matrix ι₀ ι₀ ℂ} {G₁ : Matrix ι₁ ι₁ ℂ}
    (h₀ : G₀.PosDef) (h₁ : G₁.PosDef)
    (U₀ : Matrix ι₀ ι₀ ℂ) (U₁ : Matrix ι₁ ι₁ ℂ)
    (hU₀ : U₀.det ≠ 0) (hU₁ : U₁.det ≠ 0)
    (hdet : U₀.det / U₁.det = w.embedding c) :
    cohomologyGramLog (basisCongruence G₀ U₀) (basisCongruence G₁ U₁) =
      cohomologyGramLog G₀ G₁ + Real.log (w c) := by
  rw [cohomology_gram_log_congruence h₀ h₁ U₀ U₁ hU₀ hU₁,
    hdet, NumberField.InfinitePlace.norm_embedding_eq]

/-- A nonzero trace mode carries its actual norm; its contribution cannot be silently erased. -/
theorem trace_mode_gram_norm {V ι : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [Fintype ι] [DecidableEq ι] (G₀ : Matrix ι ι ℂ) (v : V) :
    cohomologyGramNorm G₀ (Matrix.gram ℂ (fun _ : Fin 1 => v)) =
      determinantNorm G₀ / ‖v‖ := by
  unfold cohomologyGramNorm PrymSeparating.gramDeterminantNorm
  rw [singletonGram_det_re_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  rfl

/-- The trace-mode logarithmic correction is the actual vector norm. -/
theorem trace_mode_gram_log {V ι : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [Fintype ι] [DecidableEq ι] {G₀ : Matrix ι ι ℂ}
    (h₀ : G₀.PosDef) (v : V) (hv : v ≠ 0) :
    cohomologyGramLog G₀ (Matrix.gram ℂ (fun _ : Fin 1 => v)) =
      determinantLogNorm G₀ - Real.log ‖v‖ := by
  unfold cohomologyGramLog
  rw [trace_mode_gram_norm, Real.log_div (determinantNorm_ne_zero h₀)
    (norm_ne_zero_iff.mpr hv)]
  rfl

/-- Actual basis coordinates are invertible; this is derived from the basis inverse matrices. -/
theorem basis_toMatrix_det_ne_zero {V ι : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [Fintype ι] [DecidableEq ι] (b c : Module.Basis ι ℂ V) :
    (b.toMatrix c).det ≠ 0 := by
  have hprod := congrArg Matrix.det (b.toMatrix_mul_toMatrix_flip c)
  rw [Matrix.det_mul, Matrix.det_one] at hprod
  intro hzero
  simp [hzero] at hprod

/-- The full frame covariance applied to two actual pairs of inner-product bases. -/
theorem cohomology_basis_log_change {V₀ V₁ ι₀ ι₁ : Type*}
    [NormedAddCommGroup V₀] [InnerProductSpace ℂ V₀]
    [NormedAddCommGroup V₁] [InnerProductSpace ℂ V₁]
    [Fintype ι₀] [DecidableEq ι₀] [Fintype ι₁] [DecidableEq ι₁]
    (b₀ c₀ : Module.Basis ι₀ ℂ V₀) (b₁ c₁ : Module.Basis ι₁ ℂ V₁) :
    cohomologyGramLog (Matrix.gram ℂ c₀) (Matrix.gram ℂ c₁) =
      cohomologyGramLog (Matrix.gram ℂ b₀) (Matrix.gram ℂ b₁) +
        Real.log ‖(b₀.toMatrix c₀).det / (b₁.toMatrix c₁).det‖ := by
  rw [basisGram_changeBasis b₀ c₀, basisGram_changeBasis b₁ c₁]
  exact cohomology_gram_log_congruence (basisGram_posDef b₀) (basisGram_posDef b₁)
    (b₀.toMatrix c₀) (b₁.toMatrix c₁) (basis_toMatrix_det_ne_zero b₀ c₀)
    (basis_toMatrix_det_ne_zero b₁ c₁)

end ArithCoh.Parshin.PrymGramMetricAdapter

