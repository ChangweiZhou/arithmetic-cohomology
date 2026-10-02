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
