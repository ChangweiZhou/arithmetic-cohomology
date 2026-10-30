# Faltings–Riemann–Roch status

**Current (2026-10-30):** the divisor-level Riemann–Roch for the insertion-defined λ-norm
is proved sorry-free. The statement is `faltingsRiemannRoch`, explained in the section at
the end of this file. Read FRR_CRITIC_REVIEW.md for what that theorem does and does not
cover. In particular, Faltings' Theorem 1 (existence and well-definedness of the metric
on λ) is NOT formalized: χ is defined by an insertion fold along one ordering, starting
from the free norm ν0.

The historical notes below (2026-10-28) are kept for reference. The old endpoint
rr/FaltingsRRActualFinalAssembly03.lean is superseded.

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

## 2026-10-30: Faltings–Riemann–Roch proved (sorry-free)

`ArithCoh.Faltings.RiemannRochConstruction.faltingsRiemannRoch` is in rr/FaltingsRRFinalTheorem.lean. It is built, has no sorry, and `#print axioms` gives [propext, Classical.choice, Quot.sound].

Statement: χ(D) = (D·D − κ_ω(D))/2 + χ(0), with κ_ω = `actualRRLineBundleCanonicalPairing`.
- κ_ω(D) is D·omega_rel plus, on each horizontal prime E, the correction δ(E) = Σ_w mult_w Σ_{x∈E(ℂ_w)} [log‖u‖_Green − log‖eOmega u‖_res]. This is the log of the Green metric over the residue metric, transported through eOmega.
- Scope (see FRR_CRITIC_REVIEW.md, B1): χ is the arithmetic degree of det RΓ(O(D)) with the λ-norm *defined* by insertion along d.support.toList. This is a divisor-level RR, not RR for Faltings' metric.
  - "For every area density" is NOT a generalization. For A ≠ μ_Ar the insertion norm is not invariant under D ↦ D + div̂ f, because κ_ω(div̂ f) ≠ 0.
  - The theorem becomes Faltings' RR once Theorem 1 is proved for A = μ_Ar with the residue metric shown to be admissible (roadmap M3–M5).
- Inputs: the LCI regular arithmetic surface C, smooth and geometrically irreducible generic fibre, frame partitions P, area densities A, a norm ν0 on λ(O), and an auxiliary divisor omega_rel with eOmega : O(omega_rel) ≅ ω.
- No `hcanonical` and no `hConnected`. Connectedness is derived from hGI by `complexRationalPoint_preconnected`.

Known follow-ups (see FRR_ROADMAP_NOETHER.md, M1/M2):
- remove omega_rel/eOmega by proving a Cartier divisor for ω exists;
- prove independence of P and of the insertion order;
- the proof of `actualRRCanonicalSelected_exists_chart` (rr/FaltingsRRHorizontalTraceFrameCartierFactorInstance.lean) names auto-generated `_proof_N` terms of `actualRRCanonicalSelectedArithmeticIdealPointEquiv`, so it is fragile under edits to that definition.
