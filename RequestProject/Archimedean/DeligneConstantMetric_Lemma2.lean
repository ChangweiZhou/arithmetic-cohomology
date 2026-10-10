module

public import RequestProject.Archimedean.DeligneConstantMetric_Lemma1
public import RequestProject.Archimedean.DeligneConstant_Lemma4

/-!
# Adjusted Riemann–Roch metric, Lemma 2: the exact isometry

Second-worker slice (see `DeligneConstantMetric.lean` assembly). This file:
Theorem 9.2 at metric level — with the RR-adjusted source metric (weight 1)
and RR-adjusted IC2 target metric (weight `r−1`), the Deligne isomorphism is
an exact isometry — plus the §9 weight bookkeeping.

Named hypotheses used: `DeligneQuillenData` (Deligne's (9.1), [D] p. 175;
first worker's file). Proved: `deligne_exact_isometry_metric` via the first
worker's `riemann_roch_exact_isometry`.
-/

noncomputable section

namespace ArithCoh.Archimedean.DeligneConstantMetric

open ArithCoh.Archimedean.DeligneConstant

/-- Theorem 9.2 at metric level: with the RR-adjusted metrics — source
adjusted at weight 1, IC2 target at weight `r−1`, Deligne pairings
unadjusted — the Deligne isomorphism is an *exact* isometry. Consumes the
first worker's `DeligneQuillenData` (Deligne's (9.1), named hypothesis) and
`riemann_roch_exact_isometry` (proved exponent arithmetic). -/
public theorem deligne_exact_isometry_metric (D : DeligneQuillenData) :
    rrAdjustTwelve D.hQE12 1 D.a
      = D.hQLr + D.hQMr + rrAdjustTwelve D.hQIC2 (1 - (D.r : ℝ)) D.a := by
  have h := riemann_roch_exact_isometry D
  unfold rrAdjustTwelve
  linarith [h]

/-- The §9 weight bookkeeping: the source adjustment `+2a`, the (9.1)
defect `−2r·a`, and the IC2 adjustment `−2(1−r)·a` (the IC2 term sits on
the target side, so it enters with a minus sign when everything is moved
to one side) sum to zero: `2 − 2r − 2(1−r) = 0`, the paper's exponent
arithmetic (cf. the first worker's `riemann_roch_exact_isometry`).
NOTE (finisher fix 2026-10-10): the draft had `+ 2*(1−r)*a`, i.e.
`4a − 4ra = 0`, which is false in general — `ring` cannot prove it. The
sign is corrected here to match the proved Theorem 9.2. -/
public theorem rr_adjustment_balance (r : ℕ) (a : ℝ) :
    2 * a + (-2 * (r : ℝ) * a) - 2 * (1 - (r : ℝ)) * a = 0 := by
  ring

end ArithCoh.Archimedean.DeligneConstantMetric
