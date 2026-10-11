# Pinned Mathlib API audit for projective twists

Lean 4.28.0; Mathlib commit `8f9d9cff6bd728b17a24e163c9402775d9e6a365`.
This is a source/API audit, not a substitute for compilation or an axiom receipt.

## Available canonical geometry

`Mathlib/AlgebraicGeometry/ProjectiveSpectrum/Basic.lean`:

- `AlgebraicGeometry.Proj.basicOpen`, `basicOpen_mono`, `basicOpen_mul`
- `Proj.awayToSection`: actual homogeneous-localization-to-section map
- `Proj.basicOpenIsoAway`: actual positive-degree basic-open ring isomorphism
- `Proj.basicOpenIsoSpec`: actual affine basic-open scheme isomorphism
- `Proj.awayMap_awayToSection`: compatibility with actual restrictions
- `Proj.iSup_basicOpen_eq_top'`: coordinate-cover theorem used by the geometry layer

`ProjectiveSpectrum/StructureSheaf.lean` defines the actual structure sheaf by
locally represented homogeneous fractions. `Proj.one_apply` and concrete
pointwise section values allow ratio identities to be proved in actual prime
localizations without a domain hypothesis.

## Available canonical algebra

`Mathlib/RingTheory/GradedAlgebra/HomogeneousLocalization.lean`:

- `HomogeneousLocalization`, `HomogeneousLocalization.Away`: degree-zero rings
- `HomogeneousLocalization.val`, `val_injective`, `val_add`, `val_mul`
- `HomogeneousLocalization.Away.mk`: genuine same-degree homogeneous fractions
- `HomogeneousLocalization.awayMap`, `val_awayMap`, `awayMap_mk`: further localization
- `HomogeneousLocalization.Away.isLocalization_mul`: localized basic-open algebra

`Mathlib/RingTheory/Localization/Away/Basic.lean`:

- `IsLocalization.Away.invSelf`, `IsLocalization.Away.algebraMap_isUnit`
- `Localization.awayLift`: extension into a ring where the denominator is a unit

`Mathlib/Algebra/Module/GradedModule.lean`, the graded-algebra directory, and the
projective-spectrum directory were inspected for graded-module sheafification,
shift/twist, and integer-degree localization module APIs. No constructor in the
inspected pinned API supplies a graded-module-to-Proj sheaf or general `O(n)`.
The degree-zero homogeneous localization is retained rather than replaced.

## Module-sheaf infrastructure and chosen route

`Mathlib/AlgebraicGeometry/Modules/Tilde.lean` supplies
`AlgebraicGeometry.tilde` on affine Spec, with its section adjunction and
`tildeSelf`. It does not supply the required general Proj twisting-sheaf constructor.

The existing `Geometry/TwoChartGluing`, `TwoChartMorphisms`, and `TwoChartCharts`
construct actual two-chart module sheaves. The finite-family compatible-tuples
construction extends that method and proves sheafness directly from the
structure sheaf's gluing theorem.

The resulting dependency chain is:

1. Actual integer-degree submodules of `Localization (powers f)`
2. Genuine integer-power coordinate-unit frames and further-localization maps
3. Actual ratio sections and standalone cocycles
4. `BasicSectionLocalization` and `CoordinateOverlap`, with actual unit overlap
   identities and no dependency on `PNTwist`
5. `PNTwist`, instantiated from the proved finite-chart sheaf construction
6. Module-linear local-section comparisons, both pairwise chart restriction
   squares, product-to-product naturality, and common triple frames
7. The N=1 comparison with the established `P1Twist`, as a separate acceptance gate

The convention is `e_j = (X_j / X_i)^n e_i`. The final N=1 and complete audit
status is tracked in the iteration report and fresh compiler receipts; this API
audit alone does not claim those gates have passed.
