# Original real circle-trace density: checked 2026-10-13

`complexFibreOriginalSmoothRealTrace_closure_eq_RealH` now proves that the closure of the REAL-linear range of the original globally smooth real circle-trace map is exactly the real-valued closed subspace of genuine probability-Haar circle L². Its companion `complexFibreOriginalSmoothRealTrace_dense_in_RealH` gives the inclusion.

The hypotheses are the original projective flat relative curve over a number field, its complex embedding, smooth relative-dimension-one generic fibre, an actual unit-line frame chart, and containment of the closed disk of radius `exp b` in that chart target. No trace-density or boundary-extension premise is supplied.

The proof retains the actual real-part projection. Explicit same-map and same-carrier equalities reuse the previously checked Haar projection laws; pointwise scalar equalities establish that projecting the complex span of real generators lands in their real span. Continuity then transports the checked geometric Fourier-span density to the actual real range.

The retained projection producer and two new producers are covered by `WentworthOriginalRealTraceDensityAudit`, with nine ordinary-import recursive reports using only `propext`, `Classical.choice`, and `Quot.sound`. Small local coercion normalizations preserve the original statements and maps. No prerequisite builds were run.

Three original public modules are compatibility facades retaining their old public imports. These broad facades are UNCOMPILED. This is smooth boundary-test density in Haar L²; graph-norm trace continuity, harmonic exterior range, the original continuation attachment and gluing/normalization consumers remain separate validation steps. No full-branch build is claimed.
