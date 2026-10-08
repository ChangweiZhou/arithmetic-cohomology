# Complementary Wirtinger covariance and Codex handoff

## Checked result

`RequestProject.Archimedean.ChartComplementaryWirtingerCovariance` now compiles with Lean 4.28.0 and the pinned Mathlib commit. The focused audit prints the exact types and transitive axiom closures of all six new public theorems; each uses only `propext`, `Classical.choice`, and `Quot.sound`. The source SHA256 is `acaca7b806500d279c58a5ce5195cd224f73f9bf61c4187465ca835a7c1e994d`.

The four missing compiled project dependencies were rebuilt, then the new source and audit each exited zero. No full repository build was executed for this checkpoint. The adjacent verification JSON and focused output record the commands, exits, timings, types and axiom closures.

In `ArithCoh.Archimedean`:

- `localDbar_of_hasDerivAt`: a complex derivative at a point implies vanishing local dbar.
- `localDbar_mul`: the product rule for real-differentiable complex-valued coefficients.
- `localDbar_mul_of_hasDerivAt`: multiplication by a holomorphic coefficient contributes no dbar term.
- `form10_comp_complex_smul`: the literal (1,0)-form pullback multiplies its coefficient by the complex-linear derivative.
- `localDbar_comp_mul_deriv_of_analyticAt`: for `DifferentiableAt ℝ t (T z)` and `AnalyticAt ℂ T z`, the weighted coefficient `t(T(w)) * deriv T w` has dbar coefficient `localDbar t (T z) * star (deriv T z) * deriv T z`.
- `localDbarComplementary_comp_mul_deriv_of_analyticAt`: the corresponding actual alternating two-form pulls back along `fderiv ℝ T z`.

The exact declarations and hypotheses are in the adjacent compiler output. No desired transition identity, analytic torsion, or DRR conclusion is assumed by these theorems.

## Draft for the existing Codex build

The adjacent `actual-chart-DRAFT.patch` preserves the initial two-file handoff. Both files were subsequently compiled without source changes and are now in the checked source tree. See the [actual complex-fibre covariance result](ACTUAL_COMPLEX_FIBRE_COMPLEMENTARY_COVARIANCE_2026-10-08.md) for the three successful axiom queries, exact hypotheses and focused verification records. The paragraph below records the original dependency context; the draft no longer needs a first compilation.

The proposed endpoints are `complexFibreGlobalChartAt_transition_form10`, `complexFibreGlobalChartAt_transition_localDbar_mul_deriv`, and `complexFibreGlobalChartAt_transition_localDbarComplementary`. They take the actual projective flat relative curve, an embedding into ℂ, an explicit smooth generic-fibre hypothesis, actual fixed-chart points and membership in the literal transition source. The two differential statements additionally assume real differentiability of the coefficient at the transitioned point. Existing full-source chart-transition analyticity supplies the analytic hypothesis.

Their accepted project dependency cone has 55 modules, of which five were built for the generic checkpoint and 50 need compiled outputs in this recovered workspace. An existing full project build can check the draft without waiting for those local rebuilds. Suggested focused command after applying the draft: `lake --no-cache build RequestProject.Archimedean.ComplexFibreComplementaryWirtingerCovarianceAxiomAudit`. Return actual command/exit, exact source hashes, theorem types and the three axiom closures. Fixing a draft error is expected ordinary proof development.

## Shared DRR boundary and next work

The branch already includes Codex's `857fc3a8` relative horizontal DRR/Noether checkpoint and `9cd39520` tripod package. The arbitrary initial line in `relativeRR_up/down` is already supported; we will reuse those results. The published full-build receipt has its stated shared-tree scope. This checkpoint does not repeat or strengthen those build claims.

The tripod [handoff](Parshin/PrymTripodGreen/SPARKIE_HANDOFF.md) requests one actual coefficient sheaf and its geometric cohomology identified with the finite S6 models, followed by the specified analytic determinant realization with integral lattices, inverse duals, tensor ordering, Koszul signs, metric anomalies and vertical corrections retained. That is the shared target before any 63-root aggregation.

The next analytic producer is the bridge from genuine `complexLine` frame transitions to nonvanishing holomorphic functions on actual chart overlaps. Existing `lineTransition`, restriction/cocycle results, and analytic evaluation of regular sections provide ingredients; the bridge itself is still required. Scalar covariance alone does not produce line-valued Dolbeault cohomology, harmonic comparison, Quillen metrics or full DRR.

The reusable integral endpoint is `ArithCoh.SerreLambda.SERRE_lambda`, on the chosen embedding and actual integral determinant lines. The finite consumer is `ArithCoh.FiniteHermitian.cohomologyDeterminantEquiv_inverse_norm`, targeting the actual kernel/full cokernel of a finite-dimensional complex Hermitian differential. A joint bridge must compare actual maps and conventions; a Picard-class identity alone does not establish the integral lattice or metric equality. Global Mumford normalization and the global arithmetic estimate remain separate work.
