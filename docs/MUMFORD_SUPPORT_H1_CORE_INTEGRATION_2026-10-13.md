# Supported-quotient H1: checked core integration

13 October 2026

This source-only publication contains eleven checked Lean source/audit files and six compatibility facades. Detailed verification records remain local, as requested.

The focused checks establish:

- Actual closed-embedding direct image preserves degree-one vanishing, using its original injective presentation and inverse-image section map.
- Genuine local rank-one frames produce quasicoherence of the original module sheaf, without assuming a finite atlas or cohomology vanishing.
- The affine localization property gives the actual Cech coboundary and derived H1-vanishing results. The narrow H0, H1 criterion, cokernel and Cech cores retain the original declarations.

The three ordinary audit files produced nine standard-only axiom reports: `propext`, `Classical.choice`, and `Quot.sound`. No `sorry` or custom axiom was introduced. These are focused checks, not a full-project build.

## Compatibility boundary

The six accompanying facades are **UNCOMPILED**: `SheafCohomology/H0Sections`, `SheafCohomology/H1Criterion`, `Curves/H1Coker`, `SheafCohomology/CechCriterion`, `Curves/FiniteAffineCover`, and `Projective/QcohAffineVanishing`. They retain their original imports and re-export the moved declarations under unchanged names. The larger files retain their unrelated declarations. Shipping each facade together with its extracted core prevents duplicate definitions; it does not certify the broad facade imports or downstream consumers.

## Remaining attachment

The genuine quasicoherent-localization and pullback-frame inputs, followed by the literal insertion-cokernel supported-H1 consumer, remain outside this checked publication. The original two-insertion finite-model determinant specialization is still open. Incoming height-one norm and Ext-trace candidates retain their separate uncompiled status. Global canonical Mumford, same-section vertical orders, metric normalization and end-to-end arithmetic DRR are not certified complete.
