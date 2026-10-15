# Actual line-frame coefficients: checked executable recovery

Checked on 2026-10-15 against Lean 4.28.0 and Mathlib `8f9d9cff6bd728b17a24e163c9402775d9e6a365`; publication base `349eee9c27a4ef09a9e892c285f68c240314aa32`.

## Current focused acceptance

- Session **25508** passed the import-only `LineCoordinates` bridge, unchanged `LineTransitionIdentities`, `ChartLineTransitions`, and `ComplexFibreLineTransitions`, followed by the unchanged original **20-report audit**.
- Session **64919** passed unchanged `ComplexFibreLineFrameCharts`, `ComplexFibrePointLineTransitions`, and `ComplexFibreLineFrameCoefficients`, followed by its unchanged original **20-report audit**.
- All nine current stages passed ordinary **180-second / 6500-MiB / one-thread** limits. The forty named reports contain only `propext`, `Classical.choice`, and `Quot.sound`. The captures record clean compiler/lock/marker postchecks. No whole-branch build or historical resource exception is used.

The [durable receipt](../../verification/wentworth-actual-line-frame-coefficients-recovery-20261015/receipt.json) binds all nine terminal paths/hashes, exact source/configuration hashes, setup/compiler logs and stderr hashes/exits, both sessions, and the complete current source closure. The [local transition audit](../../verification/wentworth-actual-line-frame-coefficients-recovery-20261015/line-transitions-audit.log) and [full-overlap coefficient audit](../../verification/wentworth-actual-line-frame-coefficients-recovery-20261015/full-overlap-coefficients-audit.log) are retained verbatim.

## Actual objects and full-overlap argument

The carrier is the existing `ComplexRationalPoint C σ` with `complexRationalPointTopology C σ`. The coefficient sheaf is the actual pullback `complexLine C σ L`. Generic-fibre `SmoothOfRelativeDimension 1` remains explicit. The frame-chart index stores only an actual center, an algebraic open, a genuine `ModuleTrivialOn` frame and center membership. Openness, coverage and analytic compatibility are proved. `LocallyRankOne L` supplies coverage of every point; fixed-index coefficient analyticity needs the actual supplied frames, not an added global rank-one premise.

At every coordinate in the literal frame-chart transition source, the local endpoint constructs a common principal neighborhood inside both frame domains. Uniqueness of the genuine open-immersion point lift identifies the global evaluated coefficient with that local regular-section coefficient. Their equality on the open restricted overlap transfers analyticity at the given coordinate. Thus `complexFibreLineFrameCoefficient_analyticOnNhd` holds on the entire actual overlap. Nonvanishing, self, reverse-inverse and three-frame cocycle identities retain their genuine domain conditions and the convention `i-coordinate = g_ij * j-coordinate`.

The coefficient is zero outside its overlap by definition. This does not assert analyticity across the overlap boundary or off that domain, nor identify an intrinsic analytic total line bundle.

## Checked donor split and compatibility boundary

Three previously checked, source/configuration-matching cores are reused: `ModuleLineCoordinatesCore`, `ModuleRankFramesCore`, and `LocalLineFramesCore`. Their 42 exact artifact facets were reused with provenance-preserving absent-only symlinks; this transfer made **no compiler or metadata call** and did not constitute a new proof. All sixteen mathematical declaration bodies in the three cores match their original source spans byte-for-byte, including the original `LineCocycle` and `ArithmeticAmplitudeRegression` declarations. The receipt preserves their original accepted-family/compiler provenance separately from the new seven-producer/two-audit validation.

The newly checked `LineCoordinates` compatibility file publicly re-exports `LocalLineFramesCore` and retained `PullbackLocalFrames` and introduces no declaration. It deliberately drops unrelated old `ModuleRankFrames`/`FiniteAffineCover`/cohomology import exports. Compatibility of unrelated broad facades or direct imports is not certified. The exact 65-source closure of these two gates matches the pinned remote base plus these four checked source files; all 63 current producer families and 882 recorded artifact facets were rehashed. The six unchanged historical actual producers and both existing original audits are not reuploaded.

## Historical evidence and remaining work

The original 2026-10-08 source-specific successes remain historical acceptance. Earlier transport/let-normalization and audit-header failures are not successful evidence; the current source/input-bound validation is recorded independently. This is executable recovery of existing mathematics, not a new mathematical closure.

The next original restoration boundary is the actual smooth coefficient/descent and finite-frame partition/coefficient-test path. These later consumers are not certified by this packet. Prescribed global Arakelov metric/weak-domain identification and physical Green/RQ/primed-determinant comparisons retain their source-specific open statuses. Countability, local compactness and other separate topology results are not inferred from this coefficient check.
