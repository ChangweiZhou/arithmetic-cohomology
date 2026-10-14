# Checked shared original curve records

The four existing sources `Round4E.GradedPieces`, `Round4E.ProjectiveSpaceCover`,
`Round4E.ProjectiveCurve` and `RelativeCanonical.LCIAtlasCore` passed fresh,
bounded Lean 4.28 producer checks with their published source bytes unchanged.
The ordinary `Verification/MumfordCurveRecordsAudit.lean` printed five reports
using only `propext`, `Classical.choice` and `Quot.sound`.

These are the original geometric records: actual polynomial projective space,
its finite affine cover, the original closed projective embedding and flat
relative-curve structure, and its regular-immersion atlas refinement. Properness
is derived from the original projective embedding. No cohomology, trace, norm,
finite-model or metric conclusion was added as a record field.

The checked prefix is reusable by the existing Faltings meeting/vertical-ideal
receiver, the original DRR divisor comparison and Mumford's native Cartier H0
chart comparison. Their further receiving proofs are separate checks. This
restores shared proof artifacts rather than constructing another curve model.

No broad H0 closure, original local norm-to-S6 attachment, canonical global
Mumford section or metric comparison is certified by this checkpoint. Detailed
source/configuration/import-artifact and terminal records remain local.
