# Actual complex-fibre coordinate overlaps

The actual projective ratio sections now have checked basic-open identities, restriction compatibility, diagonal value one, and a two-denominator product law. Evaluating these sections at genuine over-complex scheme points gives the corresponding identities; nonzero evaluation identifies membership of the same point in the other chart.

The seven declarations use only `{K : Type} [Field K] [NumberField K]`, the existing `C : ProjectiveFlatRelativeCurve K`, and `σ : K →+* ℂ`, together with the chart indices and genuine open-point data shown below. The numerator index is arbitrary. No third-chart, smoothness, dimension, compactness, or Hausdorff assumption is added.

The modern implementation module compiled successfully under the ordinary4.5GiB profile. Its separate plain seven-query audit compiled under one specifically approved7GiB exception, retaining8GiB admission,3.25GiB reserve,180 seconds, all four locks, full external/S4 input checks before and after, and strict owned-process drain. Both successful checks had no warnings or errors. Every closure is exactly `propext`, `Classical.choice`, and `Quot.sound`.

The inherited `TwistGeneration.CoordinateBasicOpen` dependency is backed by the original full S4 acceptance and exact restored five-artifact tuple, including its eleven recursive source/configuration pins. Its older focused receipt has different three olean hashes and is explicitly not used as acceptance for the current tuple. This checkpoint does not relabel the inherited S4 tuple as a fresh S6 check.

The first attempt with `#print axioms` inside a modern module was rejected by the pinned Lean4.28 toolchain; the accepted producer keeps those commands in a separate plain audit. The ordinary audit then stopped at its RSS guard. Both unaccepted attempts are retained in `verification/coordinate-overlaps-20261007/`; neither supplies accepted artifacts or axiom conclusions.

The accepted source/artifact tuple and this audit were independently preserved and byte-verified. The machine-readable manifest binds exact sources, complete receipts/logs, artifact hashes, input brackets, scope and failures. The existing bounded-coordinate checkpoint is commit `aea739a40188a4fb6b92574364e83a430cbb3892`.

Whole-fibre compactness remains a separate uncompiled finite-cover step. No full project build was run or claimed here.

## Exact declaration types and ordered axiom closures

The following is the complete output of the accepted plain audit.

```text
@ArithCoh.Archimedean.complexFibreCurveCoordinateSection_basicOpen : ∀ {K : Type} [inst : Field K]
  [inst_1 : NumberField K] (C : ArithCoh.Curves.ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (i j : Fin (C.dimension + 1)),
  (ArithCoh.Archimedean.complexFibre C σ).basicOpen (ArithCoh.Archimedean.complexFibreCurveCoordinateSection C σ i j) =
    ArithCoh.Archimedean.complexFibreCurveChartOpen C σ i ⊓ ArithCoh.Archimedean.complexFibreCurveChartOpen C σ j
'ArithCoh.Archimedean.complexFibreCurveCoordinateSection_basicOpen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
@ArithCoh.Archimedean.complexFibreCurveCoordinateSection_basicOpen_res : ∀ {K : Type} [inst : Field K]
  [inst_1 : NumberField K] (C : ArithCoh.Curves.ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (i j : Fin (C.dimension + 1)) {W : (ArithCoh.Archimedean.complexFibre C σ).Opens}
  (hi : W ≤ ArithCoh.Archimedean.complexFibreCurveChartOpen C σ i),
  (ArithCoh.Archimedean.complexFibre C σ).basicOpen
      ((CategoryTheory.ConcreteCategory.hom (ArithCoh.Archimedean.affineSectionRestriction hi))
        (ArithCoh.Archimedean.complexFibreCurveCoordinateSection C σ i j)) =
    W ⊓ ArithCoh.Archimedean.complexFibreCurveChartOpen C σ j
'ArithCoh.Archimedean.complexFibreCurveCoordinateSection_basicOpen_res' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
@ArithCoh.Archimedean.complexFibreCurveCoordinateSection_self : ∀ {K : Type} [inst : Field K] [inst_1 : NumberField K]
  (C : ArithCoh.Curves.ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) (i : Fin (C.dimension + 1)),
  ArithCoh.Archimedean.complexFibreCurveCoordinateSection C σ i i = 1
'ArithCoh.Archimedean.complexFibreCurveCoordinateSection_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
@ArithCoh.Archimedean.complexFibreCurveCoordinateSection_comp_of_le : ∀ {K : Type} [inst : Field K]
  [inst_1 : NumberField K] (C : ArithCoh.Curves.ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (i j k : Fin (C.dimension + 1)) {W : (ArithCoh.Archimedean.complexFibre C σ).Opens}
  (hi : W ≤ ArithCoh.Archimedean.complexFibreCurveChartOpen C σ i)
  (hj : W ≤ ArithCoh.Archimedean.complexFibreCurveChartOpen C σ j),
  (CategoryTheory.ConcreteCategory.hom (ArithCoh.Archimedean.affineSectionRestriction hi))
        (ArithCoh.Archimedean.complexFibreCurveCoordinateSection C σ i j) *
      (CategoryTheory.ConcreteCategory.hom (ArithCoh.Archimedean.affineSectionRestriction hj))
        (ArithCoh.Archimedean.complexFibreCurveCoordinateSection C σ j k) =
    (CategoryTheory.ConcreteCategory.hom (ArithCoh.Archimedean.affineSectionRestriction hi))
      (ArithCoh.Archimedean.complexFibreCurveCoordinateSection C σ i k)
'ArithCoh.Archimedean.complexFibreCurveCoordinateSection_comp_of_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
@ArithCoh.Archimedean.complexFibreCurveCoordinateSection_evaluation_self : ∀ {K : Type} [inst : Field K]
  [inst_1 : NumberField K] (C : ArithCoh.Curves.ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) (i : Fin (C.dimension + 1))
  (p :
    ArithCoh.Archimedean.AffineSchemePoint (ArithCoh.Archimedean.complexFibreMap C σ)
      (ArithCoh.Archimedean.complexFibreCurveChartOpen C σ i)),
  ArithCoh.Archimedean.AffineSchemePoint.sectionEvaluation (ArithCoh.Archimedean.complexFibreMap C σ) p
      (ArithCoh.Archimedean.complexFibreCurveCoordinateSection C σ i i) =
    1
'ArithCoh.Archimedean.complexFibreCurveCoordinateSection_evaluation_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
@ArithCoh.Archimedean.complexFibreCurveCoordinateSection_evaluation_ne_zero_iff : ∀ {K : Type} [inst : Field K]
  [inst_1 : NumberField K] (C : ArithCoh.Curves.ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (i j : Fin (C.dimension + 1))
  (p :
    ArithCoh.Archimedean.AffineSchemePoint (ArithCoh.Archimedean.complexFibreMap C σ)
      (ArithCoh.Archimedean.complexFibreCurveChartOpen C σ i)),
  ArithCoh.Archimedean.AffineSchemePoint.sectionEvaluation (ArithCoh.Archimedean.complexFibreMap C σ) p
        (ArithCoh.Archimedean.complexFibreCurveCoordinateSection C σ i j) ≠
      0 ↔
    (CategoryTheory.CategoryStruct.comp (↑p) (ArithCoh.Archimedean.complexFibreCurveChartOpen C σ i).ι) default ∈
      ArithCoh.Archimedean.complexFibreCurveChartOpen C σ j
'ArithCoh.Archimedean.complexFibreCurveCoordinateSection_evaluation_ne_zero_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
@ArithCoh.Archimedean.complexFibreCurveCoordinateSection_evaluation_comp_of_le : ∀ {K : Type} [inst : Field K]
  [inst_1 : NumberField K] (C : ArithCoh.Curves.ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (i j k : Fin (C.dimension + 1)) {W : (ArithCoh.Archimedean.complexFibre C σ).Opens}
  (hi : W ≤ ArithCoh.Archimedean.complexFibreCurveChartOpen C σ i)
  (hj : W ≤ ArithCoh.Archimedean.complexFibreCurveChartOpen C σ j)
  (q : ArithCoh.Archimedean.AffineSchemePoint (ArithCoh.Archimedean.complexFibreMap C σ) W),
  ArithCoh.Archimedean.AffineSchemePoint.sectionEvaluation (ArithCoh.Archimedean.complexFibreMap C σ)
        (ArithCoh.Archimedean.AffineSchemePoint.mapOfLE (ArithCoh.Archimedean.complexFibreMap C σ) hi q)
        (ArithCoh.Archimedean.complexFibreCurveCoordinateSection C σ i j) *
      ArithCoh.Archimedean.AffineSchemePoint.sectionEvaluation (ArithCoh.Archimedean.complexFibreMap C σ)
        (ArithCoh.Archimedean.AffineSchemePoint.mapOfLE (ArithCoh.Archimedean.complexFibreMap C σ) hj q)
        (ArithCoh.Archimedean.complexFibreCurveCoordinateSection C σ j k) =
    ArithCoh.Archimedean.AffineSchemePoint.sectionEvaluation (ArithCoh.Archimedean.complexFibreMap C σ)
      (ArithCoh.Archimedean.AffineSchemePoint.mapOfLE (ArithCoh.Archimedean.complexFibreMap C σ) hi q)
      (ArithCoh.Archimedean.complexFibreCurveCoordinateSection C σ i k)
'ArithCoh.Archimedean.complexFibreCurveCoordinateSection_evaluation_comp_of_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
