# Checked executable recovery: actual complex-fibre compactness

The original ten-producer compactness chain passed focused Lean 4.28.0 checks on 2026-10-15, with Mathlib pinned to `8f9d9cff6bd728b17a24e163c9402775d9e6a365`. The unchanged endpoint audit prints five reports, all confined to `propext`, `Classical.choice` and `Quot.sound`.

## Exact actual-object scope

The carrier is the original `ComplexRationalPoint C σ`, with its explicit `complexRationalPointTopology C σ`. The proof uses the finite projective embedding supplied by `ProjectiveFlatRelativeCurve`: genuine homogeneous coordinate ratios generate the original arithmetic chart sections, and actual base change identifies their complex evaluations. The specified-generator zero locus gives compact bounded-coordinate subsets. Denominator-overlap identities normalize a nonzero coordinate of maximum modulus, so these subsets cover the same global point carrier. The resulting finite union is compact.

The original `complexRationalPoint_compactSpace` therefore proves `CompactSpace (ComplexRationalPoint C σ)` under that topology. No generic smoothness, Hausdorffness, manifold or local-compactness assumption is added. The previously recovered Hausdorff and analytic-manifold statements retain their own exact hypotheses and use the same topology.

## Current execution and historical evidence

The unchanged producers were checked in three fair dependency prefixes: four producers in session35615, three in session33551, and the last three plus audit5 in session95002. All eleven stages succeeded with the standard per-source 180 seconds, 6500 MiB and one thread. The receipt lists every source, configuration, actual session, terminal, stdout/stderr hash and retained artifact-family receipt. No artifact acquisition, dependency build or cache expansion was needed.

All ten source bodies match the original source-matching historical successes and the current remote branch bytes. Historical evidence is preserved at its own input boundary. In particular, the old CoordinateBasicOpen tuple binds earlier TwoChartCharts/TwoChartGluing bytes, alternate bootstrap receipts retain raw `qualification_passed:false`, and a historical endpoint audit needed a one-time higher-RSS exception. None of those facts is rewritten or treated as current authorization. The present complete chain, including audit5, passed with the current pinned inputs and standard limits; no historical exception was reused.

- [Exact eleven-terminal receipt](../../verification/wentworth-actual-compactness-recovery-20261015/receipt.json)
- [Actual compactness audit](../../verification/wentworth-actual-compactness-recovery-20261015/audit.log)
- [Existing actual endpoint](../../RequestProject/Archimedean/ComplexFibreCompact.lean)

## Remaining boundary

The genuine evaluated line-frame/coefficient attachment is the next source-specific executable frontier. Separate topology witnesses do not replace it. The prescribed global Arakelov metric/operator domain and the physical Green/RQ/determinant joins retain their earlier statuses. This packet records current executable recovery of historically accepted compactness, not a whole-branch build or a new analytic determinant result. The ten unchanged producers are not reuploaded.
