# Actual complex-fibre complementary covariance

The three theorems in `RequestProject.Archimedean.ComplexFibreComplementaryWirtingerCovariance` now compile. Their named axiom audit exited zero and records only `propext`, `Classical.choice`, and `Quot.sound` for each. The source is byte-identical to the earlier actual-chart DRAFT patch in checkpoint `1d057817`.

The actual coordinate map is the literal transition between two fixed global charts of the actual complex fibre. Analyticity of that transition is supplied by the existing geometric theorem on its full source. The form10 pullback, the weighted dbar coefficient, and its complementary alternating two-form are consequently derived from the checked generic covariance results.

## Exact declaration types

The declarations are in `ArithCoh.Archimedean`, with the common context:

```lean
{K : Type} [Field K] [NumberField K]
(C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
```

```lean
theorem complexFibreGlobalChartAt_transition_form10
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (p q : ComplexRationalPoint C σ) (t : ℂ → ℂ) (z : ℂ) :
    letI := complexRationalPointTopology C σ
    let T := (complexFibreGlobalChartAt C σ hSmooth p).symm.trans
      (complexFibreGlobalChartAt C σ hSmooth q)
    z ∈ T.source →
      (form10 (t (T z))).comp (fderiv ℝ T z) =
        form10 (t (T z) * deriv T z)
```

```lean
theorem complexFibreGlobalChartAt_transition_localDbar_mul_deriv
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (p q : ComplexRationalPoint C σ) (t : ℂ → ℂ) (z : ℂ) :
    letI := complexRationalPointTopology C σ
    let T := (complexFibreGlobalChartAt C σ hSmooth p).symm.trans
      (complexFibreGlobalChartAt C σ hSmooth q)
    z ∈ T.source → DifferentiableAt ℝ t (T z) →
      localDbar (fun w => t (T w) * deriv T w) z =
        localDbar t (T z) * star (deriv T z) * deriv T z
```

```lean
theorem complexFibreGlobalChartAt_transition_localDbarComplementary
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (p q : ComplexRationalPoint C σ) (t : ℂ → ℂ) (z : ℂ) :
    letI := complexRationalPointTopology C σ
    let T := (complexFibreGlobalChartAt C σ hSmooth p).symm.trans
      (complexFibreGlobalChartAt C σ hSmooth q)
    z ∈ T.source → DifferentiableAt ℝ t (T z) →
      localDbarComplementary (fun w => t (T w) * deriv T w) z =
        (localDbarComplementary t (T z)).compContinuousLinearMap (fderiv ℝ T z)
```

## Validation and scope

Lean 4.28.0, pinned Mathlib `8f9d9cff6bd728b17a24e163c9402775d9e6a365`. Fifty missing accepted project dependencies were built to make their compiled outputs available; the new source and its three-query audit then compiled successfully with one Lean thread and a normal per-module timeout. The source took about4.53s and the audit14.26s. The adjacent JSON records every required command and actual exit. No full repository build was run for this checkpoint.

This checks scalar complementary forms on actual geometric charts. It does not yet construct line-valued Dolbeault cohomology, a harmonic comparison, Quillen torsion or full DRR. The [line-transition draft](COMPLEX_LINE_TRANSITIONS_DRAFT_2026-10-08.md) is the next proposed producer and remains uncompiled at this checkpoint. Codex's relative horizontal DRR/Noether and tripod results are preserved and reused.
