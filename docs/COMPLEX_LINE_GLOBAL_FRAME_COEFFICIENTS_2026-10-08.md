# Actual frame coefficients on complete chart overlaps

The two implementation modules and their plain audit passed Lean 4.28.0. All 20 named declaration closures contain only `propext`, `Classical.choice` and `Quot.sound`. Exact types, source hashes and successful commands are recorded beside this report. No full repository build was run.

## Genuine point evaluation

`ComplexFibrePointLineTransitions` factors an actual global complex point through an algebraic open containing that point. Monicity proves the lift unique, so evaluation of the actual `lineTransition` section does not depend on a chosen point presentation. Restriction to a smaller open agrees with the existing affine-point evaluation. Self, reverse-product, nonvanishing and triple-intersection identities follow from the checked algebraic frame identities.

## Complete frame-chart overlaps

`ComplexFibreLineFrameCoefficients` uses the already constructed `ComplexFibreLineFrameChartIndex C σ L` and its actual frame-subordinate charts. For the literal transition T = chart_i.symm.trans chart_j, the coefficient g_ij evaluates the genuine frame transition at chart_i.symm(z). The total function is explicitly zero outside T.source; all geometric assertions retain their genuine domains.

The convention is source-frame coordinate = g_ij × target-frame coordinate. The checked statements give:

- g_ii(z)=1 for every z in chart_i.target;
- g_ij(z)≠0 for z in T_ij.source;
- g_ij(z)·g_ji(T_ij(z))=1 on that source;
- g_ij(z)·g_jk(T_ij(z))=g_ik(z) on the actual triple overlap;
- equality with the actual regular-section coefficient on common principal restrictions;
- `AnalyticOnNhd ℂ g_ij T_ij.source` on the complete overlap.

Analyticity is derived locally at every overlap point from `complexLineTransition_exists_commonPrincipal` and the proved evaluation equality. It is not an input field of an assumed analytic cocycle. The coefficient sheaf, frames, points, charts and all restrictions remain the actual geometric objects.

## Next use and limits

For a locally rank-one L and smooth generic fibre, the frame-chart sources already cover the complex fibre. These coefficients now supply the genuine descent weights. The next module constructs smooth target-restricted coefficient spaces and derives their line-valued dbar map from degree-zero agreement and the checked frame covariance. Values outside targets will not be retained as extra sections.

This result supplies transition data. It does not yet establish a global Dolbeault/sheaf-cohomology equivalence, harmonic/Hodge realization, a geometric Quillen metric, or full DRR. The [shared ownership handoff](DRR_SHARED_OWNERSHIP_2026-10-08.md) retains the completed Codex finite determinant comparison and the remaining actual-map/metric interfaces.
