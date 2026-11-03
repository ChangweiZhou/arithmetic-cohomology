# Checked executable recovery: actual global point topology and charted space

The unchanged original seven-source global point-topology chain and four-source chart-gluing chain passed focused Lean 4.28.0 checks on 2026-10-15, with Mathlib pinned to `8f9d9cff6bd728b17a24e163c9402775d9e6a365`. The two audits produced 11 and 25 reports, respectively, all confined to `propext`, `Classical.choice` and `Quot.sound`. The latter audit repeats the topology endpoints and also checks the charted-space construction; these are not 36 distinct new results.

## Exact original-object scope

The existing `ComplexRationalPoint C σ` subtype remains unchanged. Its explicit topology is transported from the genuine global-point wrapper built from actual affine evaluation topologies. The actual affine inclusion is an open embedding, its range is exactly underlying membership in the affine open, and those actual affine images cover. No smoothness hypothesis is needed for these topology facts.

The next four original sources retain `SmoothOfRelativeDimension 1 (genericFibreMap C)`. They recover the actual regular section-coordinate chart, choose one fixed chart at each original complex point, lift it through the genuine affine open embedding, and construct `complexFibreChartedSpace : ChartedSpace ℂ (ComplexRationalPoint C σ)` under the explicit same point topology. The atlas is exactly the range of those fixed lifted charts, and each point lies in the source of its selected centered chart. The local inverse-evaluation analyticity remains the previously checked affine-chart property.

## Historical acceptance and current execution

These eleven producer bodies and the existing ChartedSpace audit match their successful historical sources byte-for-byte. Their missing current artifacts were operational dependencies, not newly discovered mathematical gaps. This restores the source/import/config-qualified executable chain without changing the mathematical statements. Historical recorded input hashes are preserved separately from the current later extraction boundary. Unchanged existing producer sources and the existing ChartedSpace audit are not reuploaded.

Session 96732 checked the seven topology producers and focused audit11; session 88068 checked the four charted-space producers and original audit25. Thirteen bounded stages succeeded, each with 180 seconds, 6500 MiB and one thread. The focused topology audit contains 11 checks and 11 reports; the existing charted-space audit has 27 checks and 25 reports. No artifact acquisition, broad cache get, dependency compilation or whole-branch build was used for these two gates.

- [Compact source-bound receipt](../../verification/wentworth-actual-topology-charted-space-recovery-20261015/receipt.json)
- [Topology audit output](../../verification/wentworth-actual-topology-charted-space-recovery-20261015/topology-audit.log)
- [Charted-space audit output](../../verification/wentworth-actual-topology-charted-space-recovery-20261015/charted-space-audit.log)
- [Existing actual point topology](../../RequestProject/Archimedean/ComplexFibrePointTopology.lean)
- [Existing actual charted space](../../RequestProject/Archimedean/ComplexFibreChartedSpace.lean)

## Separate boundary retained

A `ChartedSpace` does not by itself provide analytic transitions. The next original cut proves local common-principal compatibility and then analyticity on the full overlap source and inverse target of these same fixed charts. `IsManifold`, Hausdorffness, countability and analytic compactness remain separate. This recovery does not establish the prescribed global Arakelov metric/operator domain or the physical Green/RQ/determinant comparison. Their prior source-specific statuses are unchanged, and no new mathematical closure or whole-branch acceptance is claimed.
