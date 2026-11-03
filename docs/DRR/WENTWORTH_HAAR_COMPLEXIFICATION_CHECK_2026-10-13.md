# Canonical Haar real/complex interface, 2026-10-13

Three narrow producers and their ordinary eight-endpoint axiom audit passed with Lean 4.28.0 under unchanged 180-second, 6500-MiB, single-thread limits. Every report uses only `propext`, `Classical.choice` and `Quot.sound`. The six-source closure reuses the qualified CircleFourier and PeriodicTrace families without prerequisite builds.

The checked narrow interface retains the original probability-Haar L² circle, its pointwise real-part projection, and the actual closed real-valued subspace. It proves projection idempotence, the fixed-point description, closedness and membership of the original real periodic traces.

For a bounded real-linear endomorphism B of that precise subspace, the existing construction gives the complex-linear map B_C(v)=B(Re v)+i B(Im v). It uses the genuine pointwise Haar projections, has norm at most 2‖Re_H‖‖B‖, agrees with B on every real input, and is the unique complex-linear extension with that property. The real/imaginary decomposition is proved on the actual L² classes.

The cores preserve the original qualified names and mathematical statements. Current-Mathlib repairs make Lp parameters explicit, expose projection/function coercions before the original AE rewrites, resolve a local-notation subtype-map lookup and normalize scalar identities. All original public imports and the mode-specific remainder remain at the old paths; these compatibility modules are uncompiled. Earlier source-only comments are superseded only for the checked core packet.

This validates the canonical-complexification branch needed by the original compact-fibre continuation. Its separate real geometric continuation and density/range chain still need their own checks before the actual geometric composition can be attached. The physical DtN identity, trace/Fredholm bridge and determinant normalization remain later gates. No full branch build is claimed.
