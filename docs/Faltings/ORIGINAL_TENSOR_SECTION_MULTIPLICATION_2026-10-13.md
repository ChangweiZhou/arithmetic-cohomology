# Original tensor-map multiplication normalization

The existing `TwistTensorSectionNormalization` formulas are now checked: the genuine sheafified tensor/kernel isomorphism followed by the original insertion-kernel inclusion acts on a pure section tensor by literal ideal-section multiplication. This fixes its scalar normalization on every open.

The original sheafification-unit insertion, postcomposition and naturality declarations move unchanged into `SerreLambda/SheafTensorSectionCore`. The broad `SheafTensorFrameCoordinates` facade retains its original imports and remaining declarations and reexports the new core. That compatibility facade is explicitly uncompiled.

The two narrow producers and ordinary seven-declaration axiom audit passed under the existing limits on 2026-10-13. The incoming normalization needed one current kernel-API spelling, explicit structure-section scalar types and typed inverse-isomorphism/calc normalization; no mathematical premise was added. Detailed source-bound evidence remains local.

These formulas are the actual-map input for the original point/product inclusion comparisons. They do not establish the universal product comparison or final determinant insertion-order coherence by themselves.
