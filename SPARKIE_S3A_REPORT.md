# S3A: closed-immersion pushforward and cohomology transport

Status: S3A mathematical implementation is complete, with the final arithmetic specialization focused-checked at 2026-10-02 06:25:44 UTC. Every new proof module has a source/dependency-matched successful focused receipt. This is scoped mathematical completion; the deferred full build, broad regressions, source scan, and endpoint axiom audit are not claimed.

## Canonical geometry and repository

The work starts from the history-preserving canonical consolidation, merge commit `c9a7d84bcb1141da35ada928374cfea62b915d10`, on stacked branch `iteration-3-closed-immersion-cohomology` (PR #5). It uses the existing actual projective space, structure morphism, standard opens, module sheaves, and `ProjectiveFlatRelativeCurve`. No second projective space or `PNTwist` is introduced. Aristotle's F2 remains separate.

Lean is pinned to 4.28.0 and Mathlib to `8f9d9cff6bd728b17a24e163c9402775d9e6a365`. Scoped missing APIs are proved/backported in project files; the library pin is unchanged. Attributions are recorded in `docs/THIRD_PARTY_NOTICES.md` and `docs/CLOSED_IMMERSION_BACKPORT_NOTICES.md`.

## Mathematical construction

- CI1/CI3: `PushforwardSections` identifies actual direct-image sections with sections on inverse-image opens, proves restriction and coefficient naturality, and preserves the canonical base-ring action on global sections.
- CI2: `ExactPushforward` proves actual closed-immersion direct-image exactness in the module-sheaf category. The underlying abelian-sheaf argument uses local surjectivity inside the image and the open complement outside it. It proves injective preservation using the genuine inverse/direct-image adjunction and left exactness of inverse image.
- CI4/CI8: `DerivedAdjunction` localizes the actual complex adjunction and gives the Ext comparison. `DerivedTransport` connects the section-representing free sheaves to Mathlib's actual `Sheaf.H'`, proving every-degree transport, coefficient naturality, canonical `HR`-linearity, and the over-base scalar square. Exactness alone is not used as a substitute for the derived comparison.
- Affine coherence infrastructure: `AffineQuasicoherent` proves the canonical tilde–sections counit is an isomorphism for actual quasicoherent sheaves, using genuine local presentations and denominator clearing. `AffinePushforward` proves actual affine direct-image restriction-of-scalars and finite/Noetherian finite-presentation statements.
- Genuine line-bundle input: `LineBundleCoherence` proves quasicoherence and finite presentation from actual local rank-one frames. `FiniteLineBundleAtlas` obtains a finite affine trivializing atlas from pointwise local frames and compactness. `AffineLineBundle` derives finiteness of actual affine sections by localization descent; no section-finiteness or cohomology-finiteness premise is inserted.
- Actual local models: `RestrictionPushforward` and `AffineBaseChange` construct open base-change and canonical affine-Spec comparison. `ChartCompatibility` proves genuine overlap transitions and their cocycle; `CoherenceDescent` transports finite presentations through actual open/over-site equivalences.
- CI5–CI7 assembly: checked `ChartModules`, `ProjectiveChartModules`, `GlobalCoherence`, and `ProjectivePushforward` connect the ingredients to the canonical projective charts and actual arithmetic curve. `arithmeticCurve_pushforward_isFinitePresentation_of_localFrames` and `arithmeticCurve_pushforward_isQuasicoherent_of_localFrames` start with genuine pointwise local frames and derive the finite atlas from properness. `arithmeticCurve_sheafH_linearEquiv` uses the specified actual structure maps and C.overBase.
- Raw-section refinement: checked `SectionModuleComparison` identifies the canonical chart module linearly with the actual raw sections on the inverse-image open. Its target-ring action is literally restriction of scalars along i.app U; raw-section finiteness/finite presentation are derived, not assumed.

## Evidence and remaining gates

Each focused success has an exact source/dependency hash record and promoted artifact hashes in `verification/focused-runs/receipts/`. Failed or interrupted attempts remain separate and are never presented as successes. `scripts/proof_status.py` distinguishes current source-matched proof successes from the API signature probe and pending sources.

Following the user's later instructions, the final repository-wide build, broad regressions, forbidden-source scan, and CI1–CI8 endpoint axiom audit are deferred until S3A and S3B mathematical work is done and the newest Aristotle results are semantically integrated. Only focused checks needed to construct/connect proofs run during implementation. Historical receipts are not described as fresh.
