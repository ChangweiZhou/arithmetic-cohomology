# Composed signed-Haar rank-one check, 2026-10-13

Two narrow cores and their ordinary six-endpoint axiom audit passed with Lean 4.28.0, under the unchanged 180-second, 6500-MiB, single-thread limits. All reports use only `propext`, `Classical.choice` and `Quot.sound`. Seven existing families were reused; no prerequisite build was needed.

On the original complex probability-Haar circle Hilbert space, for any bounded complex-linear right factor E, the checked producers retain the full signed Fourier basis and transfer weights. They prove norm-summability of the composed blocks, their total bound 4‖E‖ε/(1−ε)³, and the literal two rank-one terms with input vectors E†e₊ and E†e₋. Each separate rank-one norm is at most its scalar weight times ‖E‖. No commutation or Fourier-diagonal assumption is used.

The composed core preserves its original declaration bodies. The adjoint core adds the scalar-weight namespace explicitly and factors its norm proof through a generic unit-vector lemma using Mathlib’s `rankOne_comp` and `opNorm_comp_le`, resolving a default-heartbeat failure. Original operator definitions, theorem statements and qualified names are unchanged.

Both old module paths retain all original public imports and re-export the new cores. These broad compatibility facades remain **uncompiled**. Earlier source-only comments are superseded only for the two checked cores.

The original geometric continuation is already constructed in source from a smooth projective-flat relative curve, a number-field embedding, the unit coefficient line, actual frame partition and area density, and a chart containing the outer closed disk with a≤b. Its real-density/range and canonical complexification chains still lack accepted artifacts here. Thus the actual geometric specialization, its DtN comparison, and the trace/Schatten/Fredholm determinant bridge remain separate validation or mathematical gates. No full branch build is claimed.
