# Faltings–Riemann–Roch status (2026-10-28)

NOT yet proved. Endpoint: rr/FaltingsRRActualFinalAssembly03.lean (to be restated in
line-bundle form, see FRR_PLAN_AFTER_REVIEW.md, decisions).

Built and verified (no sorry): vertical increment (VerticalQuadraticHead),
horizontal insertion step (short route: SuffixInsertionAbsolute,
RetainedSupportEvaluationN, HorizontalUnitConstant, HorizontalHeadInsertionDirect),
restriction-degree side (… FixedWordRestrictionDegree, DatumScaleDegree),
ResidueCanonicalNorm, 02–08 (chart-independence lemmas; optional now).
ResidueCanonicalNorm09: unfinished, not in lakefile roots.
Residue metric (chosen chart): rr/FaltingsRRResidueMetric.lean built (no sorry); the
  endpoint restatement and FRR_ENDPOINT_REWIRING.md are NOT done yet.
Finite residue duality, built (no sorry): ResidueDualityDelta (easy half J·B^∨ ⊆ B),
  Socle, Fibre, Koszul, Idempotent, Lattice. ResidueDualityTate (285 lines) is
  UNFINISHED and not built (not in roots). FRR_RESIDUE_DUALITY_PLAN.md if present.
  (Build status judged by .olean newer than source; re-check with `lake build` next session.)

Decisions: line-bundle endpoint; residue norm defined via a CHOSEN chart per point
(chart independence off the critical path); residue duality only in the case FRR needs;
abandoned routes in abandoned/ and FRR_ADJUNCTION_DECISION.md.

Remaining:
1. Residue norm via chosen chart + new endpoint statement; rewire 7 residue/adjunction
   modules (ResidueFrame, ResidueEvaluation, ResidueRepresentative, ResiduePointNorm,
   ResidueDeterminant, AdjunctionProductFormula, CanonicalRestrictionIntersection),
   then HorizontalQuadraticHead and the final assembly.
2. Finite residue duality: finish the hard half (ResidueDualityTate) and the scalar c′ facts for AdjunctionProductFormula (FRR_DIRECT_ADJUNCTION_DESIGN.md; started:
   rr/FaltingsRRResidueDuality*.lean, FRR_RESIDUE_DUALITY_PLAN.md if present).
3. hConnected from hGI.
4. Speed: VerticalFixedPowerChi file check 565 s (optimization stopped by user, not done);
   HorizontalPowerHeadTransport two declarations 67–85 s.
Tools: /home/user/rrwork (tl.sh, lb.sh, slot.sh, bisect.py, sorry_prefix.py,
include_scan.py, AGENT_BRIEF.md) — not in the repo.
