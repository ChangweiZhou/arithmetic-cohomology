# Closed-immersion API capability record

Pinned environment: Lean 4.28.0; Mathlib `8f9d9cff6bd728b17a24e163c9402775d9e6a365`.
This is an implementation-time capability record, not the deferred endpoint axiom audit or full-build acceptance report.

## Actual categories and functors

- Use `AlgebraicGeometry.Scheme.Modules.pushforward` on actual `X.Modules` objects. The sections identity and restriction compatibility are in the checked `PushforwardSections.lean`; no replacement sheaf is introduced.
- The underlying abelian-sheaf direct image agrees with `TopCat.Sheaf.pushforward AddCommGrpCat`. The actual inverse/direct-image adjunction is `TopCat.Sheaf.pullbackPushforwardAdjunction`.
- `SheafOfModules.IsQuasicoherent` and `SheafOfModules.IsFinitePresentation` are the actual pinned predicates. Coherence is recorded by these two properties, never by cohomology finiteness.
- Actual finite presentations use `SheafOfModules.Presentation`, `QuasicoherentData`, and `presentationTilde`. Their signatures are freshly checked by `CoherenceApiProbe.lean`; this probe alone proves no geometric endpoint.

## Exactness and injectives

The pinned API did not provide the needed closed-embedding result directly. `ExactPushforward.lean` proves it from actual local-surjectivity criteria: source neighborhoods handle points in the closed image, and its open complement handles points outside. It derives preservation of epimorphisms, homology, finite colimits, and short exact sequences for the actual module-sheaf functor.

Injective preservation is proved in the abelian-sheaf category used by `Sheaf.H'`, using the genuine right adjoint of a left-exact inverse-image functor. It is not inferred merely from exactness of module direct image.

## Derived comparison

The pinned `Ext` API lacks the convenient newer adjunction bridge. Checked `DerivedAdjunction.lean` constructs the actual complex adjunction, localizes it to derived categories, and obtains all-degree additive Ext equivalences with coefficient naturality in both directions. `DerivedTransport.lean` connects this to the actual section-representing free abelian sheaves and canonical geometric scalar actions; its final wrapper passed a focused check at 2026-10-02 05:35:44 UTC, including the canonical all-degree scalar square and specified over-base equivalence.

## Open restriction and affine algebra

Checked `OpenRestriction.lean` supplies isolated, attributed backports for the over-site/actual-open restriction comparison. Checked `AffineLocalization.lean` supplies restriction-of-scalars localization and finite basic-open covering helpers. Checked `FinitePresentation.lean` constructs genuine finite presentations of tilde modules and the unit sheaf, and transports them under isomorphisms. Checked `AffinePresentation.lean` proves the canonical tilde counit is an isomorphism from an actual global presentation and proves actual affine section finiteness from finite global generators.

`AffineLocalizing.lean` subsequently passed at 05:40:24 UTC, establishing the actual Spec-map localization/counit bridge. `RestrictionPushforward.lean` passed at 05:38:33 UTC, establishing actual open base-change and scheme-isomorphism-square transport. The general affine quasicoherent comparison and line-bundle-to-global-chart assembly are still being developed. Their unchecked source files are not acceptance evidence. No Mathlib version change is made.

## Evidence and deferred work

Each checked module has a source/dependency-matched successful receipt in `verification/focused-runs/receipts/`. The final CI1–CI8 endpoint audit, broad regression suite, forbidden-source scan, and full repository build are deferred according to the user's later sequencing instruction: S3A, S3B, newest Aristotle semantic integration, then full build. Only focused compilation needed to develop the proofs runs meanwhile.

Checked at 05:47:07: `ChartCompatibility` constructs actual local-model overlap comparisons and proves their cocycle on common refinements. Checked at 05:48:22: `CoherenceDescent` proves finite-presentation bind/local-to-global and transports genuine presentations between the actual open subscheme and over site. These are focused development receipts, not the deferred global audit.

At 06:00:40 UTC, `AffineQuasicoherent` passed: the actual affine QC-to-tilde bridge and affine direct-image QC preservation are proved on the pinned version. `LineBundleCoherence` (05:55:11), `FiniteLineBundleAtlas` (05:57:35), and `AffineBaseChange` (05:59:06) also passed. Only the later finite-chart/global assembly remains pending among these implementation steps.

Final scoped assembly: ChartModules, ProjectiveChartModules, GlobalCoherence, SectionModuleComparison, and ProjectivePushforward all passed with exact receipts. The final arithmetic specialization completed at 06:25:44 UTC. This completes S3A mathematical work, while the requested broader audits/build remain deferred.
