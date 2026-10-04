# S6: actual S3B augmentation quasi-isomorphism

The concrete augmentation gate is proved for the existing map. This commit descends from `f99fe05d9f0fed25c0461f25f90a7a851b69204f`; it preserves the all-column trace, actual S3B matrices, coordinate equivalences, affine-row exactness, and source K-projectivity.

```lean
ArithCoh.PNSerre.s3bAugmentation_quasiIso
  (R : Type) [CommRing R] (N : ℕ) [IsNoetherianRing R]
  (F : (ArithCoh.Projective.space R N).Modules) [F.IsFinitePresentation]
  (hN : 0 < N) :
  QuasiIso (ArithCoh.PNSerre.s3bAugmentation R N F hN)
```

Its source is the entire untruncated S3B Laurent total; its target is the resolved sheaf's existing `sheafCechComplexZ`. The map remains the actual presentation-based augmentation already constructed in f99. No flatness or projectivity of F, no K-projectivity of the target Cech complex, and no truncation of resolution terms is assumed.

## Concrete proof

`S3BCochainRows` assembles the actual affine section-row lifts into each Cech degree. `S3BCechCone` uses Mathlib's actual mapping cone and canonical projections, with differential `(u,v) ↦ (-d_T u, epsilon(u)+d_C v)`. `S3BColumns` inserts genuine sheaf cochains in one S3B column and verifies its horizontal differential and augmentation evaluation.

`s3bConeCechLevel p k` removes only Cech degrees below p. The filtration starts at the whole cone and is zero at N+1. `s3bCone_cycle_correction` constructs a boundary that raises each actual cone cycle from level p to p+1, using the proved S3B cochain rows. The finite induction gives `s3bAugmentationCone_acyclic`; the distinguished triangle of the same augmentation gives the stated quasi-isomorphism. This uses finite Cech degree, without an infinite-convergence assumption or discarding resolution columns.

## Focused validation

All five added Lean files passed focused checks under Lean 4.28.0 and Mathlib `8f9d9cff6bd728b17a24e163c9402775d9e6a365`. The receipts contain exact recursive source/configuration and artifact hashes. `S3BAugmentationAudit.log` records the full interfaces and named axiom closures for the actual augmentation, the three cochain-row theorems, concrete cycle correction, actual cone acyclicity, and actual augmentation quasi-isomorphism. All seven closures use only `propext`, `Classical.choice`, and `Quot.sound`. No full build or CI pass is claimed.

## Remaining S6 work

The full X0 and torsion-producing `[O --2--> O]` derived regressions are next, including the actual nonflat cokernel sheaf. The finite projective model must be compared with the S3B total over one common actual Cech realization, with a homotopy-commuting triangle and both projective models K-projective. The augmentation must not be dualized merely by assuming its Cech target K-projective.

Geometric Ext identification, normalized change-of-equations/localization/gluing, chosen-embedding derived Serre assembly, and canonical integral SERRE-lambda remain open. Existing regular-equation and conormal work should be reused. The negative transpose, cokernel torsion, determinant coherence, and the distinction between a derived comparison and a canonical determinant comparison remain required. S6 is not yet complete.
