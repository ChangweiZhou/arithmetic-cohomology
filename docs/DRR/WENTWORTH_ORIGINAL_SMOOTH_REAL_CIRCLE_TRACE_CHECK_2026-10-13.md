# Original smooth real circle trace: checked narrow cut (2026-10-13)

The three cores `ComplexFibreScalarRealDiskPointwise`, `ComplexFibreScalarCircleTraceLinearCore`, and `ComplexFibreSmoothRealCircleTraceCore` passed with the ordinary `WentworthOriginalSmoothRealCircleTraceAudit` (eight recursive reports, only standard axioms). The exact scope used 169 project sources including the audit, 165 retained families, and no prerequisite compiler invocations. Compiler times were 7.896, 5.788, 4.394, and 38.258 seconds under the unchanged 180-second / 6500-MiB / one-thread limits.

## Actual objects and hypotheses

The carrier is the original globally smooth scalar space on the complex fibre of a projective flat relative curve over a number field, with a complex embedding and smooth relative dimension one. The selected original unit-line frame chart must contain the closed coordinate disk of radius `exp b` (or the stated larger disk).

The original compact chart extension gives the real disk field and its boundary values. Its genuine probability-Haar circle L2 trace is real-linear in the actual smooth scalar. The checked squared-norm identity retains the exact factor `(2 * Real.pi)⁻¹` multiplying the angular boundary mass. `complexFibreSmoothScalarRealCircleTraceAt` is the original real-part trace on that carrier; the two circle-value congruence producers identify actual L2 elements, including cutoff-independent boundary values.

## Compatibility and validation boundary

All moved declaration bodies and qualified names are unchanged. The only source correction adds the explicit existing `WentworthCollarL2Estimate` import needed for `boundaryTrace_norm_sq`; the earlier missing-import failure is retained locally. Six original modules become compatibility facades preserving every old public import and all unmoved declarations. These six broad facades are UNCOMPILED. No full-branch build is claimed.

The actual Fourier-mode realization, real trace-range density, graph-norm completion, harmonic exterior continuation, and geometric nuclear/Fredholm attachment remain separate validation gates. No arbitrary continuation operator is substituted, and no harmonic range or gluing normalization follows merely from this smooth trace cut.

Source base: `1d1be46ba85e9ee54aa02b13c9720e9caa1b301b`. Detailed source, setup, artifact-transfer and compiler evidence is retained locally; the three producer families and ordinary audit are source-bound.
