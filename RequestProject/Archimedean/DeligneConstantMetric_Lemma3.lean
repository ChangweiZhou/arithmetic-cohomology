module

public import RequestProject.Archimedean.DeligneConstantMetric_Lemma1
public import RequestProject.Archimedean.DeligneConstant_Lemma1
public import RequestProject.Archimedean.DeligneConstant_Lemma3
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Adjusted Riemann–Roch metric, Lemma 3: Quillen vs Faltings at metric level

Second-worker slice (see `DeligneConstantMetric.lean` assembly). This file:
the metric-level Quillen–Faltings data (Theorems 7.3, 7.4 with `a(g)`
imported from the first worker via `jorgensonAg`), its projection to the
first worker's constant-level `MetricRelations`, and the named analytic
input `QuillenAnalyticData` (Quillen = L² − analytic torsion).

Named hypotheses used: `QuillenAnalyticData` (heat expansion / zeta
regularization defining the torsion is the analytic core; heat-zeta
stream). Proved: `faltings_delta_metric`, `toMetricRelations`,
`rrMetric_quillen_analytic`.
-/

noncomputable section

namespace ArithCoh.Archimedean.DeligneConstantMetric

open ArithCoh.Archimedean.DeligneConstant

/-- Metric-level Quillen–Faltings data: metrized lines carrying the Quillen
and Faltings metrics, with `a(g)` imported from the first worker and the
structure constant `c = c_{Δ,Ar}`. The analytic content (Quillen metric via
heat kernel / zeta regularization; Theorem 7.4's Chern-form proof) is the
named input `QuillenAnalyticData` below. -/
public structure QuillenFaltingsMetric (ζd : ℝ) where
  g : ℕ
  Q : MetrizedLine
  F : MetrizedLine
  Theta : MetrizedLine
  c : ℝ
  delta : ℝ
  /-- (R1): `h_Q = (a(g) − 2c)/4 + h_Θ`. -/
  rel_Q : Q.logNorm = (jorgensonAg ζd g - 2 * c) / 4 + Theta.logNorm
  /-- (R2): `h_F = δ/4 + h_Θ`. -/
  rel_F : F.logNorm = delta / 4 + Theta.logNorm
  /-- (R3) = Theorem 7.4: `h_F = −c − 2·log(2π) + h_Q`. -/
  rel_FQ : F.logNorm = -c - 2 * Real.log (2 * Real.pi) + Q.logNorm

/-- The metric-level relations project to the first worker's constant-level
`MetricRelations`. -/
public def toMetricRelations (M : QuillenFaltingsMetric ζd) : MetricRelations :=
  { a := jorgensonAg ζd M.g, c := M.c, delta := M.delta,
    hQ := M.Q.logNorm, hF := M.F.logNorm, hTheta := M.Theta.logNorm,
    rel_Q := M.rel_Q, rel_F := M.rel_F, rel_FQ := M.rel_FQ }

/-- Theorem 7.3 at metric level:
`δ(X) + 8·log(2π) = −6·c_{Δ,Ar}(X) + a(g)` — the paper's consistency check,
proved from the metric-level relations. -/
public theorem faltings_delta_metric (M : QuillenFaltingsMetric ζd) :
    M.delta + 8 * Real.log (2 * Real.pi)
      = -6 * M.c + jorgensonAg ζd M.g := by
  have h := M.rel_F
  rw [M.rel_FQ, M.rel_Q] at h
  linarith [h]

/-- Named analytic input: the Quillen log-norm decomposes as the L²
log-norm minus analytic torsion, `h_Q = h_{L²} − log det* Δ`. The heat
expansion and zeta regularization defining `log det* Δ` are the analytic
core (heat-zeta stream's territory); the torsion's relation to `a(g)` is
Theorem 1.2 (first worker's territory). -/
public structure QuillenAnalyticData where
  hL2 : ℝ
  logDet : ℝ
  hQ : ℝ
  /-- The Quillen metric is the L² metric modified by analytic torsion. -/
  quillen_def : hQ = hL2 - logDet

/-- The RR-adjusted metric applied to an analytically realized Quillen
line: the adjustment composes with the torsion decomposition. -/
public theorem rrMetric_quillen_analytic (A : QuillenAnalyticData) (w a : ℝ) :
    (rrMetric ⟨A.hQ⟩ w a).logNorm = A.hL2 - A.logDet + w * a / 6 := by
  rw [rrMetric_logNorm, A.quillen_def]
  rfl

end ArithCoh.Archimedean.DeligneConstantMetric
