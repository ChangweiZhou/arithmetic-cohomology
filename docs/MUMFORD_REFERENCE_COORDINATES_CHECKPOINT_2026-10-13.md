# Checked original S6 reference-coordinate normalization

2026-10-13. `OriginalS6ReferenceCoordinatesCore` and its ordinary eight-declaration axiom audit passed focused Lean 4.28 checks. All eight reports use only `propext`, `Classical.choice`, and `Quot.sound`.

The checked original declarations fix a common order-preserving finite index convention, compute the actual reference determinant and determinant ideal, and prove reference-change composition and cancellation of the fixed-index reindexing. They retain the original theorem names and mathematical statements. One proof was repaired: the determinant-ideal equality now applies the native basis-change theorem directly, without adding a scalar-tower premise. The remaining extracted proof bodies are unchanged.

The exact checked `IntegralDeterminantAlgebraCore` is integrated with its original owner movement. Four import-preserving compatibility facades move atomically with the two cores. Their remaining broad bodies have not been compiled; their newly added public imports target module-backed sources. Detailed verification records remain local.

This is a checked algebraic prerequisite of the original finite-flat norm comparison. The actual geometric-to-fixed-ideal transport draft and the newer atlas-defect/dual-fraction candidates are not certified by this check. Full-map atlas independence, global norm/Deligne choice independence, intrinsic embedding independence, the canonical Mumford section and its own orders, and the same-map GAGA/metric/degree endpoint remain separate obligations.
