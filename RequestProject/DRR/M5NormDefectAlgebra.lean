module

public import RequestProject.Archimedean.M5NormDefectCore
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! Exact declaration-body extraction from RequestProject/DRR/ArithmeticDRRIsometry_Lemma1.lean.
The old module retains all prior public imports and re-exports this core.
No declaration name, statement or proof body is changed. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open ArithCoh.Archimedean

namespace ArithCoh.DRR.Isometry

/-- Tensor-power metrization: the n-th tensor power of a metrized line. -/
def powMetrizedLine (L : M5MetrizedLine) (n : ℕ) : M5MetrizedLine where
  genNorm := L.genNorm ^ n
  genNorm_pos := pow_pos L.genNorm_pos n

/-- The defect of a composite is the sum of the defects.
    If μ : L₁ → L₂ and ν : L₂ → L₃, then ν∘μ : L₁ → L₃ (scalar ν*μ)
    has defect d(μ) + d(ν). -/
theorem normDefect_comp (L₁ L₂ L₃ : M5MetrizedLine) (μ ν : ℂ)
    (hμ : μ ≠ 0) (hν : ν ≠ 0) :
    m5NormDefect L₁ L₃ (ν * μ) =
      m5NormDefect L₁ L₂ μ + m5NormDefect L₂ L₃ ν := by
  have h1 : (0 : ℝ) < ‖μ‖ * L₂.genNorm / L₁.genNorm :=
    m5NormDefect_arg_pos L₁ L₂ μ hμ
  have h2 : (0 : ℝ) < ‖ν‖ * L₃.genNorm / L₂.genNorm :=
    m5NormDefect_arg_pos L₂ L₃ ν hν
  unfold m5NormDefect
  rw [norm_mul, ← neg_add, ← Real.log_mul (ne_of_gt h1) (ne_of_gt h2)]
  congr 1
  have g1 : L₁.genNorm ≠ 0 := ne_of_gt L₁.genNorm_pos
  have g2 : L₂.genNorm ≠ 0 := ne_of_gt L₂.genNorm_pos
  field_simp

/-- The defect scales linearly under tensor powers:
    d(μ^⊗n) = n · d(μ). Requires n > 0 (for n = 0 both sides degenerate). -/
theorem normDefect_pow (L₁ L₂ : M5MetrizedLine) (μ : ℂ) (n : ℕ) (hn : 0 < n) :
    m5NormDefect (powMetrizedLine L₁ n) (powMetrizedLine L₂ n) (μ ^ n) =
      (n : ℝ) * m5NormDefect L₁ L₂ μ := by
  -- Division powers: (a/b)^n = a^n / b^n for real a b.
  have hdivpow : (L₂.genNorm / L₁.genNorm) ^ n
      = (L₂.genNorm ^ n) / (L₁.genNorm ^ n) := by
    rw [div_eq_mul_inv, mul_pow, inv_pow, ← div_eq_mul_inv]
  -- Key: the log argument is an n-th power (genNorm projections are rfl).
  have key : ‖μ ^ n‖ * (powMetrizedLine L₂ n).genNorm / (powMetrizedLine L₁ n).genNorm
      = (‖μ‖ * (L₂.genNorm / L₁.genNorm)) ^ n := by
    show ‖μ ^ n‖ * (L₂.genNorm ^ n) / (L₁.genNorm ^ n)
      = (‖μ‖ * (L₂.genNorm / L₁.genNorm)) ^ n
    simp only [norm_pow, mul_pow, hdivpow]
    ring
  unfold m5NormDefect
  rw [key, Real.log_pow]
  ring

/-- Adjusting the target metric: scaling the target generator norm. -/
def adjustTarget (L₂ : M5MetrizedLine) (d : ℝ) : M5MetrizedLine where
  genNorm := L₂.genNorm * Real.exp d
  genNorm_pos := mul_pos L₂.genNorm_pos (Real.exp_pos d)

/-- Jorgenson's move: adjusting the target metric by exp(d), where d is the
    defect, makes the isomorphism an EXACT isometry (defect 0).
    This is the Riemann–Roch metric: rather than an isometry up to the
    multiplicative constant exp(d), one gets an exact isometry. -/
theorem normDefect_adjust_exact (L₁ L₂ : M5MetrizedLine) (μ : ℂ) (hμ : μ ≠ 0) :
    m5NormDefect L₁ (adjustTarget L₂ (m5NormDefect L₁ L₂ μ)) μ = 0 := by
  have harg : (0 : ℝ) < ‖μ‖ * L₂.genNorm / L₁.genNorm :=
    m5NormDefect_arg_pos L₁ L₂ μ hμ
  -- Freeze the defect as `d` so `unfold` only hits the outer occurrence.
  set d := m5NormDefect L₁ L₂ μ with hd
  -- The adjusted defect argument factors as (original argument) * exp(d).
  have hexpand : ‖μ‖ * ((adjustTarget L₂ d).genNorm) / L₁.genNorm
      = (‖μ‖ * L₂.genNorm / L₁.genNorm) * Real.exp d := by
    unfold adjustTarget
    ring
  unfold m5NormDefect
  rw [hexpand, Real.log_mul (ne_of_gt harg) (Real.exp_ne_zero _), Real.log_exp, hd]
  unfold m5NormDefect
  ring

end ArithCoh.DRR.Isometry
