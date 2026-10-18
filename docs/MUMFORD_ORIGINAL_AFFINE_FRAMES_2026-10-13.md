# Actual finite affine common frames: checked milestone

The original `moduleRankFrameOfRestrictionIso` and `lineCoordinatesOfRestrictionIso` derive natural section coordinates from genuine free restriction isomorphisms. The original `localFrames_of_locallyRankOne` therefore produces sectionwise local frames from local rank one. The same construction supplies `commonFrames` and, on a quasi-compact scheme, the actual finite affine common cover `affineCommonFrames`. Coordinate frames or a cover are not supplied as extra premises.

Three narrow producers and the ordinary audit passed local Lean 4.28 checks. Five reports use only `propext`, `Classical.choice` and `Quot.sound`. The checked modules are `ModuleRankFramesCore`, `LocalLineFramesCore`, `AffineCommonFramesCore` and `OriginalAffineCommonFramesCoreAudit`. The original mathematical bodies are unchanged; the affine-cover core explicitly imports the official affine-scheme API. The existing free-sheaf predecessor was reused with exact source-bound evidence.

Five compatibility facades retain their original imports and remaining declarations and ship atomically; these broad facades remain uncompiled. Detailed verification records stay local.

Next: construct the actual Cartier H0 chart presentation from the original line's rank-one geometry, without a supplied chart isomorphism. The original omega/square and reference-coordinate attachments, fixed-ideal H4 squares, global descent, canonical Mumford section/orders and full DRR remain open.
