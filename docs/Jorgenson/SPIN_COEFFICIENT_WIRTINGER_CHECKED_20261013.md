# Literal scalar-coefficient Wirtinger symbol

The narrow `ForwardSpinFlatDolbeaultSymbolCore` producer and its ordinary six-report audit passed bounded checks on 2026-10-13 with standard Lean axioms. It differentiates the literal exponential plane waves, including half-spin frequencies, and proves the real and imaginary symbol parts and the exact scalar identity `lambda = 4 * normSq sigma`.

All original public declaration names and statements are retained. The initial extraction preserved the original declaration bodies byte-for-byte; the checked retry only reordered polynomial/I-squared simplification and removed two already-finished tactic steps. Detailed source-bound evidence remains local.

This is an atomic compatibility extraction: the original `ForwardSpinFlatDolbeaultOriginalSymbol` facade keeps every prior import and publicly imports the new core, with each moved declaration defined only once. That broad facade remains explicitly UNCOMPILED. Only the narrow producer and its ordinary audit were checked; no full-branch build is claimed.

The factor four concerns scalar coefficients in the Euclidean trivialization. Identifying the intrinsic spin-line differential, its (0,1)-form target metric, smooth/Sobolev domains and canonical Quillen convention requires separate geometric producers. No universal determinant constant is assigned here.
