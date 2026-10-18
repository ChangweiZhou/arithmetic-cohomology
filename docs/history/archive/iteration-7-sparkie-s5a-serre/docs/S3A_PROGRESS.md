# S3A implementation checkpoint

Canonical base: history-preserving merge c9a7d84bcb1141da35ada928374cfea62b915d10 (PR4).

Focused successes with source/import/artifact-matched receipts:

- PushforwardSections: actual sections/restrictions, canonical base-ring-linear global sections and the base-action commuting square
- ExactPushforward: actual closed-immersion module-sheaf direct-image exactness and short-exact preservation; actual inverse-image left exactness and abelian direct-image injective preservation
- DerivedAdjunction: the genuine all-degree Ext additive comparison and coefficient naturality obtained by localizing the actual complex adjunction; the final sheaf/HR wrapper is still being developed
- OpenRestriction: equivalence between over-site module sheaves and actual restriction to scheme opens, with unit compatibility
- AffineLocalization: localization composition/restriction of scalars, basiswise sheaf-isomorphism criterion and compact basic-cover helpers
- FinitePresentation: actual tilde FP from module FP, finite global presentation to sheaf FP, genuine one-generator unit presentation and QC/FP iso transport

All-q closed-immersion sheaf cohomology transport, full pushforward QC/FP and affine chart modules remain in development. No completed S3A acceptance or general finiteness claim.

For one needed module on the pinned Linux environment, run `python3 scripts/run_focused.py <relative Lean source>`. It invokes the pinned Lake environment by default and records exact focused receipts; optional validated environment/cache reuse is environment-specific. It does not start a full repository build.

Current order: finish S3A; finish S3B; semantically merge newest Aristotle archive (9); full repository build at the end. Broad regressions/audits remain deferred. F2 belongs to Aristotle. See CURRENT_WORKFLOW.md and THIRD_PARTY_NOTICES.md.

## Subsequent focused development

- 2026-10-02 05:23 UTC: `AffinePresentation.lean` passed with matched source/dependencies. It proves the actual canonical tilde counit from a global presentation and finite actual affine sections from finite global generators.
- The derived sheaf-cohomology wrapper, affine localization bridge, open base-change, and global coherence assembly remain under development. These are not completed CI4–CI7 claims.
- Publication verified at commit `7ff82717abb145ad012949519aa0e8c419808200`: all eleven Git blobs matched the exact checkpoint payload.

- 2026-10-02 05:35:44 UTC: `DerivedTransport.lean` passed without diagnostics, with exact source/import/artifact hashes. This establishes CI4 actual all-degree sheaf-cohomology transport and CI8 canonical scalar compatibility, including over-base linear equivalences. Global QC/FP and chart assembly remain unfinished.

- 2026-10-02 05:48 UTC: further focused checks passed for actual open base-change (`RestrictionPushforward`), affine localization/counit transport (`AffineLocalizing`), actual overlap cocycle (`ChartCompatibility`), and finite-presentation descent/over-site transfer (`CoherenceDescent`). Final affine QC and global arithmetic assembly remain pending.

- 2026-10-02 06:00:40 UTC: `AffineQuasicoherent.lean` passed without diagnostics. The canonical affine tilde–sections counit is now an isomorphism for genuine quasicoherent sheaves, and actual affine direct image preserves quasicoherence. `LineBundleCoherence`, `FiniteLineBundleAtlas`, and `AffineBaseChange` also passed; the final finite-section/chart and global arithmetic wrappers remain pending.

## Scoped mathematical completion

At 2026-10-02 06:25:44 UTC, the final ProjectivePushforward specialization passed without diagnostics. CI1–CI8 now hold for the actual geometric inputs, including pointwise local frames, derived finite atlas, actual finite chart/raw section modules, QC/FP pushforward, and all-degree canonical O_K-linear cohomology transport. All new proof leaves have source/dependency-matched focused receipts. Broad acceptance checks remain deferred until S3B and the newest Aristotle semantic merge are complete.
