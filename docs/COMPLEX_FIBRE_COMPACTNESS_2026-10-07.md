# Compactness of the actual complex fibre

The actual finite bounded-coordinate cover and whole-fibre compactness are checked. The separate plain audit reports exactly the standard axioms `propext`, `Classical.choice`, and `Quot.sound` for all five named declarations. Both the producer and audit have independently verified private preservation.

The new proof covers the existing type of genuine complex rational points by finitely many compact bounded-coordinate images. Every point first lies in an actual standard projective chart. Among its evaluated coordinate ratios, the proof chooses an index of maximal norm. The diagonal ratio is one, so the selected ratio is nonzero and the basic-open identity places the same scheme-valued point in the selected chart.

The point is lifted to the intersection of the original and selected charts. Actual open-inclusion maps identify both restricted points with the original lifts. The checked two-denominator product law, valid for an arbitrary numerator index, then shows that every ratio in the selected chart has norm at most one. Zero numerator ratios need no additional chart-membership hypothesis.

The finitely many actual images of these unit-bounded coordinate subsets therefore cover the unchanged global point type. Their previously checked compactness gives compactness of the whole space for the explicitly installed `complexRationalPointTopology`. The final declaration provides a `CompactSpace` witness for that topology; it does not install a global topology or compactness instance.

The assumptions remain `{K : Type} [Field K] [NumberField K]`, the existing `C : ProjectiveFlatRelativeCurve K`, and `σ : K →+* ℂ`. There is no additional smoothness, dimension, compactness, Hausdorffness, or third-chart assumption. The conclusion concerns the existing analytic topology on genuine complex scheme-valued points, not a topology chosen merely to force compactness.

The implementation is a modern Lean module and the named axiom audit is a separate plain file. Exact declarations, hypotheses, compilation results, artifact hashes and ordered named closures are recorded in the final machine-readable manifest and complete audit log. Historical S4 inputs and recent producer tuples retain their original acceptance origins and complete pre/post qualification.

This is a focused compactness checkpoint. No full project build, smooth manifold construction, Dolbeault theorem, analytic torsion construction, or determinant realization is claimed by it.

## Checks and resource scope

The implementation compiled on its first ordinary 4.5 GiB attempt. The initial plain audit stopped at that RSS guard and is preserved as an unaccepted attempt. A fresh exact-source five-query 7 GiB exception then succeeded once, retaining 8 GiB admission, 3.25 GiB live reserve, 180 seconds, all four shared locks, complete input checks before and after, and strict owned-process drain. No concurrent helper ran during that exception. The ordinary profile and earlier exceptions are unchanged; the new exception is consumed. Exact resource measurements and artifacts are in the accompanying manifest and raw receipts.

The accepted overlap predecessor is commit `a76704186d98170703897e008e343fa383f164cb`. Its original S4 dependency evidence and all three imported recent producer tuples retain their original guard, registry, binding, reset and artifact identities.

## Exact declaration types and ordered axiom closures

The following is the complete output of the accepted plain audit.

```text
@ArithCoh.Archimedean.complexFibreCurveChartOpen_exists : ∀ {K : Type} [inst : Field K] [inst_1 : NumberField K]
  (C : ArithCoh.Curves.ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) (x : ↥(ArithCoh.Archimedean.complexFibre C σ)),
  ∃ i, x ∈ ArithCoh.Archimedean.complexFibreCurveChartOpen C σ i
'ArithCoh.Archimedean.complexFibreCurveChartOpen_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
@ArithCoh.Archimedean.complexRationalPoint_exists_boundedCoordinates : ∀ {K : Type} [inst : Field K]
  [inst_1 : NumberField K] (C : ArithCoh.Curves.ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (p : ArithCoh.Archimedean.ComplexRationalPoint C σ),
  ∃ j p',
    ArithCoh.Archimedean.ComplexFibreAffinePoint.toComplexRationalPoint C σ
          (ArithCoh.Archimedean.complexFibreCurveChartOpen C σ j) p' =
        p ∧
      ∀ (k : Fin (C.dimension + 1)),
        ‖ArithCoh.Archimedean.AffineSchemePoint.sectionEvaluation (ArithCoh.Archimedean.complexFibreMap C σ) p'
              (ArithCoh.Archimedean.complexFibreCurveCoordinateSection C σ j k)‖ ≤
          1
'ArithCoh.Archimedean.complexRationalPoint_exists_boundedCoordinates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
@ArithCoh.Archimedean.complexFibreCurveBoundedCoordinates_iUnion_eq_univ : ∀ {K : Type} [inst : Field K]
  [inst_1 : NumberField K] (C : ArithCoh.Curves.ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ),
  ⋃ i,
      ArithCoh.Archimedean.ComplexFibreAffinePoint.toComplexRationalPoint C σ
          (ArithCoh.Archimedean.complexFibreCurveChartOpen C σ i) ''
        {p |
          ∀ (j : Fin (C.dimension + 1)),
            ‖ArithCoh.Archimedean.AffineSchemePoint.sectionEvaluation (ArithCoh.Archimedean.complexFibreMap C σ) p
                  (ArithCoh.Archimedean.complexFibreCurveCoordinateSection C σ i j)‖ ≤
              1} =
    Set.univ
'ArithCoh.Archimedean.complexFibreCurveBoundedCoordinates_iUnion_eq_univ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
@ArithCoh.Archimedean.complexRationalPoint_isCompact_univ : ∀ {K : Type} [inst : Field K] [inst_1 : NumberField K]
  (C : ArithCoh.Curves.ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ), IsCompact Set.univ
'ArithCoh.Archimedean.complexRationalPoint_isCompact_univ' depends on axioms: [propext, Classical.choice, Quot.sound]
@ArithCoh.Archimedean.complexRationalPoint_compactSpace : ∀ {K : Type} [inst : Field K] [inst_1 : NumberField K]
  (C : ArithCoh.Curves.ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ),
  CompactSpace (ArithCoh.Archimedean.ComplexRationalPoint C σ)
'ArithCoh.Archimedean.complexRationalPoint_compactSpace' depends on axioms: [propext, Classical.choice, Quot.sound]
```
