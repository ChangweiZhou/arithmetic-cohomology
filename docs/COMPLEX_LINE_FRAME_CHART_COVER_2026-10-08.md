# An actual chart cover subordinate to complex-line frames

`ComplexFibreLineFrameCharts` and its plain named audit compiled on their first attempts. All 16 named declarations have only `propext`, `Classical.choice` and `Quot.sound`. Exact elaborated types are in the adjacent focused output; commands, source hashes and timings are in the verification JSON. No full repository build was run.

## Construction and hypotheses

The common context is a number field K, an actual projective flat relative curve C over its integers, an embedding σ into ℂ, and smooth relative dimension one of the generic-fibre map. For an actual coefficient sheaf L, an index `ComplexFibreLineFrameChartIndex C σ L` contains a genuine complex point, an algebraic frame open, a `ModuleTrivialOn (complexLine C σ L)` frame, and membership of that center in the frame open. It contains no assumed analytic transition, topology or coverage conclusion.

`complexRationalPoint_isOpen_preimage_open` derives that every algebraic open has open inverse image in the actual analytic point topology, using genuine affine/principal neighborhoods. `complexRationalPoint_continuous_underlyingPoint` follows.

`complexFibreLineFrameChart` restricts the existing fixed global chart to the inverse image of its actual frame open. The coordinate and inverse functions remain the literal ones; the new source and target record the smaller valid domains. Source/target membership therefore genuinely implies membership in the frame domain.

For `LocallyRankOne L`, `complexFibreLineFrameChart_exists_at` constructs an index centered at any prescribed genuine point, and `complexFibreLineFrameChart_sources_cover` proves their sources cover the entire complex fibre. Every index's center is in its source and has coordinate zero.

`complexFibreLineFrameChart_transition_analyticOnNhd` and its two-direction version derive analyticity of the actual restricted coordinate transitions from the already proved full global transitions. No separate transition analyticity hypothesis is supplied.

## Next interface and limits

This resolves the cover-subordination prerequisite for line-valued coefficient descent. The next step is to define and prove the actual frame coefficients on complete chart overlaps, then construct smooth coefficient families on the restricted targets and their dbar map. The degree-zero coefficient relation belongs in the section definition; the differentiated degree-one relation must follow from the checked actual frame-dbar covariance.

This checkpoint does not construct the global section complex, identify Dolbeault with sheaf cohomology, realize harmonic/Hodge metrics, or prove Quillen/DRR. The [shared ownership handoff](DRR_SHARED_OWNERSHIP_2026-10-08.md) and Codex's finite determinant comparison remain the downstream interfaces.
