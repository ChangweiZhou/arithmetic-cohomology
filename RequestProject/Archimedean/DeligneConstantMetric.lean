module

public import RequestProject.Archimedean.DeligneConstantMetric_Lemma1
public import RequestProject.Archimedean.DeligneConstantMetric_Lemma2
public import RequestProject.Archimedean.DeligneConstantMetric_Lemma3
public import RequestProject.Archimedean.DeligneConstant_Lemma1
public import RequestProject.Archimedean.DeligneConstant_Lemma4

/-!
# The adjusted Riemann–Roch metric — assembly (Jorgenson §9)

Second-worker slice of the Deligne-constant stream, split per the
divide-and-rule directive into small lemma files:

- `DeligneConstantMetric_Lemma1`: metrized lines, the adjusted metric
  `rrMetric`, its log-norm, the 12th-power form.
- `DeligneConstantMetric_Lemma2`: Theorem 9.2 at metric level
  (`deligne_exact_isometry_metric`) and the weight bookkeeping.
- `DeligneConstantMetric_Lemma3`: Quillen vs Faltings at metric level
  (Theorems 7.3, 7.4), projection to constant-level `MetricRelations`,
  and the named analytic input `QuillenAnalyticData`.

This assembly file only imports the lemmas and states the main theorem:
with Jorgenson's evaluated `a(g) = (1−g)·a(0)` (imported from the first
worker via `jorgensonAg` — the degeneration/spectral argument is theirs,
not redefined here), the RR-adjusted Deligne data is an exact isometry.

Named hypotheses used: `DeligneQuillenData` (Deligne's (9.1), [D] p. 175).
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.DeligneConstantMetric

open ArithCoh.Archimedean.DeligneConstant

/-- Main theorem: with `a(g) = (1−g)·a(0)` (Jorgenson's evaluation, imported
via `jorgensonAg`), the Riemann–Roch-adjusted Deligne isomorphism is an
exact isometry — source adjusted at weight 1, IC2 target at weight `r−1`,
Deligne pairings unadjusted. -/
theorem deligne_exact_isometry_ag (ζd : ℝ) (g : ℕ) (D : DeligneQuillenData)
    (ha : D.a = jorgensonAg ζd g) :
    rrAdjustTwelve D.hQE12 1 (jorgensonAg ζd g)
      = D.hQLr + D.hQMr
        + rrAdjustTwelve D.hQIC2 (1 - (D.r : ℝ)) (jorgensonAg ζd g) := by
  rw [← ha]
  exact deligne_exact_isometry_metric D

end ArithCoh.Archimedean.DeligneConstantMetric
