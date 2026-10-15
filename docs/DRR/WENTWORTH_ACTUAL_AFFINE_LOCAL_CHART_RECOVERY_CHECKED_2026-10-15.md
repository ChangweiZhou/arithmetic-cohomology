# Checked executable recovery: actual complex-fibre affine local charts

The unchanged original complex-fibre smooth-presentation receiver and seven-source affine-local chart chain passed focused Lean 4.28.0 checks on 2026-10-15, with Mathlib pinned to `8f9d9cff6bd728b17a24e163c9402775d9e6a365`. The two audit executions produced three reports across the two named endpoints, using only `propext`, `Classical.choice` and `Quot.sound`.

## Exact original-object scope

Both endpoints retain the explicit hypothesis `SmoothOfRelativeDimension 1 (genericFibreMap C)`. The smooth-presentation receiver selects an affine neighborhood with an actual affine point mapping to the given `ComplexRationalPoint C σ`, and a submersive presentation of the actual section algebra.

`complexFibre_exists_affineLocalChart` then gives an `OpenPartialHomeomorph` from the actual selected `ComplexFibreAffinePoint C σ U` space to ℂ. The lifted point lies in its source and maps to zero. For every actual section on U, evaluation along the chart inverse is `AnalyticOnNhd` throughout the open target. This is the genuine affine-point local chart, with the original point factorization and section evaluations.

## Historical acceptance and current execution

These are existing exact sources with successful historical checks. Their absence from the current executable artifact boundary was operational, not a new mathematical gap. The current calls restore the actual prerequisite chain and independently qualify its current imports/configuration. They do not assert that every older broad import closure is identical to the later narrow source extraction. The source bodies remain unchanged; this packet does not reupload them or claim new mathematical closure.

Eight bounded producer calls and two audit calls succeeded across the smooth receiver and local-chart gates. Every call used its own setup and source-bound inputs, with 180 seconds, 6500 MiB and one thread. Five exact official cache archives already held locally supplied only 20 missing import facets; the 26,054 previous manifest mappings remained unchanged. No network acquisition, broad cache get, dependency compilation or whole-branch build was used for that restoration.

- [Compact source-bound receipt](../../verification/wentworth-actual-affine-local-chart-recovery-20261015/receipt.json)
- [Smooth receiver audit](../../verification/wentworth-actual-affine-local-chart-recovery-20261015/presentation-audit.log)
- [Actual local-chart audit](../../verification/wentworth-actual-affine-local-chart-recovery-20261015/local-chart-audit.log)
- [Existing local-chart source](../../RequestProject/Archimedean/ComplexFibreLocalChart.lean)
- [Existing local-chart audit source](../../RequestProject/Archimedean/ComplexFibreLocalChartAudit.lean)

## Boundary retained

The chart source is open in the selected affine point space's evaluation topology. This recovery does not certify the global rational-point topology, affine-open embeddings, overlap compatibility, atlas gluing, `IsManifold`, analytic compactness, global Arakelov metric/operator domain, or physical Green/RQ/determinant comparison. Their separate prior source-specific statuses remain unchanged. The next actual critical-path boundary is the original global point topology and affine embedding/overlap construction, not a substitute abstract manifold.
