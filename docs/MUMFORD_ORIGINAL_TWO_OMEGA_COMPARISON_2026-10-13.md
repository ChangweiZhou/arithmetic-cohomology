# Original two-omega comparison: checked milestone

The checked conormal-frame adjunction line now has a genuine sheaf isomorphism to the original RelativeCanonical.omegaAdj used by DRR's omegaLine.

- The source and target use the identical original curve, immersion, regular cover, rank and ambient canonical pullback.
- The comparison uses the inverse determinant of their actual mixed conormal-frame matrix. Its exact chart-unit multiplier is proved.
- The native degree-zero cohomology map commutes with the actual section map of that same isomorphism.
- Three narrow producers and the ordinary eight-report audit passed with only propext, Classical.choice and Quot.sound. The affine-section donor is reused unchanged.

Import RequestProject.RelativeCanonical.OriginalTwoOmegaComparison. The main endpoints are ArithCoh.Mumford.OriginalConormal.Comparison.originalOmegaAdjIso and originalOmegaAdjIso_nativeH0.

The ordinary Lean source closure above passed; its proof acceptance is unchanged. A later receiving review found a concrete integration defect in six compatibility facades: IdealSections, AffineIdealModel, GlobalConormalCharts, ArithmeticConormalFrames, ArithmeticDeterminantLines and ArithmeticAdjunctionLine retain Lean's `module` header but publicly import ordinary, non-`module` cores. Lean 4.28 rejects that import boundary. These six facades are known incompatible in this state, not simply awaiting a build. SectionModuleComparison is the seventh uncompiled facade and does not introduce this specific boundary.

The DRR receiving package is held pending a separately validated header/visibility repair. Within the accepted 98-source closure, 17 producer files are ordinary sources; no already-module producer depends on them in that closure. A bounded migration is being assessed, preserving the checked ordinary snapshots. The original frame-map bodies remain unchanged, apart from deriving their quasicoherence instance from the checked closed-immersion theorem.

This closes the literal carrier attachment. Intrinsic dualizing identification, different-embedding compatibility, the global canonical Mumford section and its orders, and the same-map metric/degree comparison remain separate obligations.
