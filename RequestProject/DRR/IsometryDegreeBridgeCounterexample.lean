module

public import RequestProject.DRR.ArithmeticDRRScopedDegreeCore
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith

/-! The legacy universal IsometryDegreeBridge is impossible: on the same
unit-norm line with mu=2, it gives 0=-log 2. Actual arithmetic degree
is handled in the number-field Noether.Comparison module. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
open ArithCoh.Archimedean
namespace ArithCoh.DRR.Isometry
/-- The discarded premise is reproduced locally for this regression only.
It is not the scoped `IsometryDegreeBridge I` accepted on main. -/
structure LegacyUniversalDegreeBridge where
  deg : M5MetrizedLine → ℝ
  deg_defect : ∀ (L₁ L₂ : M5MetrizedLine) (μ : ℂ), μ ≠ 0 →
    deg L₁ = deg L₂ + m5NormDefect L₁ L₂ μ

theorem no_universal_isometryDegreeBridge (B : LegacyUniversalDegreeBridge) : False := by
  let L : M5MetrizedLine := ⟨1, by norm_num⟩
  have h := B.deg_defect L L (2 : ℂ) (by norm_num)
  have hdef : m5NormDefect L L (2 : ℂ) = -Real.log (2 : ℝ) := by
    norm_num [m5NormDefect, L]
  rw [hdef] at h
  have hlog : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  linarith
end ArithCoh.DRR.Isometry
