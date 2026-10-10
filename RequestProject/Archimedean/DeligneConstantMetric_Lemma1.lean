module

public import RequestProject.Archimedean.DeligneConstant
public import RequestProject.Archimedean.DeligneConstant_Lemma4
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Adjusted Riemann–Roch metric, Lemma 1: metrized lines

Second-worker slice (see `DeligneConstantMetric.lean` assembly). This file:
`MetrizedLine`, the adjusted metric `rrMetric` (Definition 9.1 at metric
level), its log-norm meeting the first worker's `rrAdjust`, and the
12th-power form `rrAdjustTwelve`.

Named hypotheses used: none beyond the imports.
-/

noncomputable section

namespace ArithCoh.Archimedean.DeligneConstantMetric

open ArithCoh.Archimedean.DeligneConstant

/-- A metrized line, recorded at the level the paper's §9 computes with: a
distinguished generator and its log-norm. -/
public structure MetrizedLine where
  logNorm : ℝ

/-- Definition 9.1 at metric level: the Riemann–Roch adjusted metric is the
Quillen metric rescaled by `exp(w·a/6)` — the log-norm shifts by `w·a/6`.
Weight `w = 1` on the determinant line, `w = r−1` on the IC2 line, `w = 0`
on Deligne pairings ((9.2)–(9.5)). -/
@[expose] public def rrMetric (M : MetrizedLine) (w a : ℝ) : MetrizedLine :=
  ⟨M.logNorm + w * a / 6⟩

/-- The adjusted metric's log-norm is the first worker's `rrAdjust`: the
metric definition meets the constant-level calculus. -/
public theorem rrMetric_logNorm (M : MetrizedLine) (w a : ℝ) :
    (rrMetric M w a).logNorm = rrAdjust M.logNorm w a := by
  rfl

/-- The adjustment at the 12th-power level: `h ↦ h + 2·w·a`, matching the
paper's (9.2)/(9.3) scalings. -/
@[expose] public def rrAdjustTwelve (h w a : ℝ) : ℝ := h + 2 * w * a

/-- The 12th-power adjustment is 12 times the metric adjustment. -/
public theorem rrAdjustTwelve_eq (hQ w a : ℝ) :
    rrAdjustTwelve (12 * hQ) w a = 12 * rrAdjust hQ w a := by
  unfold rrAdjustTwelve rrAdjust; ring

end ArithCoh.Archimedean.DeligneConstantMetric
