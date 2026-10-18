# Checked actual exterior-frame scalar bridge

2026-10-13, `codex/mumford-branch`.

The actual top-exterior transition coefficient is now proved equal to the determinant of the original coefficient-module map in its two genuine bases. The base ring is any commutative ring. The scalar-extension formula and its transport through a compatible field equivalence are also checked. No norm-map or scalar-comparison equality is assumed.

This validates the existing three mathematical endpoints from `OriginalS6ExteriorFrameScalarBridge`, under their original namespace and names. The ring-level expression now uses the actual basis determinant: the previous source attempted to use the field-only S6 `determinantScalar` over a general commutative ring. The exact `frameTransitionScalar` definition is retained, and the proofs use the already checked wedge and determinant scalar-extension formulas.

Two producer cores and the ordinary three-endpoint audit passed focused Lean 4.28 checks. All three reports contain only `propext`, `Classical.choice`, and `Quot.sound`. Detailed verification records remain local. The two compatibility facades preserve every previous public import and their remaining declarations; these broad facades are explicitly **uncompiled**.

## Exact remaining chain

The downstream `OriginalS6SemilinearExteriorFixedScalar` still needs its ring-level intermediate expressions repaired to the same basis determinant and independently checked. The original native H0/Cartier adapters and local reference-generator chain remain uncompiled; their Bv-linear versus Sv-linear compositions need explicit scalar restriction. These inputs must supply the three actual determinant-frame-to-fixed-ideal maps before tensor/inverse-dual composition closes both original H4 transport squares. This milestone does not certify those curve-specific squares, global Dedekind descent, the canonical Mumford section, or full DRR.
