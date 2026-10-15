# Checked executable recovery: actual complex-fibre analytic manifold

The original four-source full-overlap transition chain and original one-source analytic-manifold endpoint passed focused Lean 4.28.0 checks on 2026-10-15, with Mathlib pinned to `8f9d9cff6bd728b17a24e163c9402775d9e6a365`. The focused audits produced eight and one reports, all confined to `propext`, `Classical.choice` and `Quot.sound`.

## Actual carrier, topology and fixed atlas

The carrier remains the original `ComplexRationalPoint C σ`. Its explicit `complexRationalPointTopology C σ` and fixed `complexFibreChartedSpace C σ hSmooth` are the previously recovered actual point topology and chosen affine charts. The hypothesis remains `SmoothOfRelativeDimension 1 (genericFibreMap C)`.

Principal restriction and common-principal compatibility discharge the regular-coordinate assumptions from the retained selected-chart data. They establish analyticity on the entire source of every transition between the same fixed chosen global charts, with the inverse analytic on its target. The original `complexFibre_isManifold` then applies the standard atlas criterion to these full-overlap transitions and proves `IsManifold (modelWithCornersSelf ℂ ℂ) ω (ComplexRationalPoint C σ)` under those explicit local instances. No arbitrary replacement carrier, topology or atlas is introduced.

## Historical acceptance and current execution

All five producer bodies match their successful historical sources byte-for-byte and already exist unchanged on the branch. Missing executable artifacts were operational dependencies; these gates recover the current source/import/config-qualified chain without changing any mathematical statement or proof. Historical recorded input hashes remain separate from the later checked-core extraction boundary. The unchanged existing producers are not reuploaded.

Session 91660 passed four transition producers and audit8. Session 89799 passed the manifold producer and audit1. All seven bounded stages succeeded, each with 180 seconds, 6500 MiB and one thread. The receipt records exact source, configuration, terminal, stdout/stderr and capture hashes. No artifact acquisition, dependency compilation, broad cache get or whole-branch build was used for these gates.

- [Compact source-bound receipt](../../verification/wentworth-actual-complex-manifold-recovery-20261015/receipt.json)
- [Transition audit output](../../verification/wentworth-actual-complex-manifold-recovery-20261015/transitions-audit.log)
- [Manifold audit output](../../verification/wentworth-actual-complex-manifold-recovery-20261015/manifold-audit.log)
- [Existing actual global transitions](../../RequestProject/Archimedean/ComplexFibreGlobalTransitions.lean)
- [Existing actual analytic-manifold endpoint](../../RequestProject/Archimedean/ComplexFibreIsManifold.lean)

## Separate remaining boundary

Hausdorffness, second countability and analytic compactness are separate assertions and are not certified by these gates. The prescribed global Arakelov metric/operator domain, coefficient analytic attachment and physical Green/RQ/determinant comparison retain their earlier source-specific statuses. This is executable recovery of already accepted historical mathematics, not a claim of new whole-branch closure.
