# Checked semilinear determinant and exterior scalar transport

The three narrow semilinear cores and their ordinary five-endpoint audit passed local Lean checks on 2026-10-13. The audit reports only `propext`, `Classical.choice`, and `Quot.sound`.

The checked results preserve the exact coefficient-ring equivalence, native scalar extension, both actual bases, and their commuting linear maps into a common generic space. They prove that the fixed generic determinant transition is exactly the image of the geometric top-exterior frame coefficient. The integral-base intermediate uses the genuine basis determinant; no determinant scalar is assumed.

Checked sources:
- `OriginalS6SemilinearBasisCore`
- `OriginalS6SemilinearTwoBasisTransitionCore`
- `OriginalS6SemilinearExteriorFixedScalarCore`
- `OriginalS6SemilinearFixedScalarAudit`

The three old public modules are included atomically as import-preserving compatibility facades. Their broad original-geometry closures remain uncompiled. The later declarations in `OriginalS6SemilinearReferenceDeterminant` are unchanged. The old source-only comments describe those uncompiled facades and original curve candidates, not the newly checked cores.

The actual original H0 comparison square, native reference-generator chain and original curve specialization still need verification. Full component-map naturality into the fixed ideals, the two H4 tensor/inverse-dual transport squares, global integral norm descent and the canonical Mumford isomorphism remain open. This is a focused intermediate proof, not an end-to-end Mumford or DRR certification. Detailed build metadata remains local.
