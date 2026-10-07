# Wirtinger covariance on actual complex-fibre chart overlaps

The generic covariance and its actual full-chart specialization are checked. Separate plain four-query and three-query audits report exactly `propext`, `Classical.choice`, and `Quot.sound` for all seven named declarations. All four producer/audit phases have independently verified private preservation.

The generic result derives the coordinate law for the existing literal coefficient `dbarCoefficient A = (A 1 + Complex.I * A Complex.I) / 2`. For a continuous real-linear map `A : ℂ →L[ℝ] ℂ` and `a : ℂ`, precomposition with complex multiplication by `a` changes the coefficient by the factor `star a`. Consequently, if `f` is real differentiable at `g z` and `HasDerivAt g a z`, then

```lean
localDbar (f ∘ g) z = localDbar f (g z) * star a
localDbarForm (f ∘ g) z =
  (localDbarForm f (g z)).comp (fderiv ℝ g z)
```

The one-form equality concerns actual continuous real-linear maps; its proof uses `form01 b`, whose value on a tangent vector `v` is `b * star v`. The conjugate factor is proved from the literal real derivative and fixed coefficient convention.

The specialization uses the unchanged type `ComplexRationalPoint C σ`, with the existing `complexRationalPointTopology C σ` installed explicitly inside each statement. The assumptions are `{K : Type} [Field K] [NumberField K]`, `C : ProjectiveFlatRelativeCurve K`, `σ : K →+* ℂ`, and the explicit geometric hypothesis

```lean
hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)
```

For `p q : ComplexRationalPoint C σ`, the transition is exactly

```lean
T := (complexFibreGlobalChartAt C σ hSmooth p).symm.trans
  (complexFibreGlobalChartAt C σ hSmooth q)
```

The previously checked full-source analyticity of this transition supplies its actual complex derivative at every `z ∈ T.source`. The two covariance statements further retain `DifferentiableAt ℝ f (T z)`. Their conclusions use `star (deriv T z)` for the scalar coefficient and pullback by `fderiv ℝ T z` for the literal `(0,1)` one-form. No smaller overlap, supplied transition factor, or assumed covariance identity replaces the actual fixed-chart transition.

## Exact actual-fibre declaration types

The following signatures are transcribed from the accepted producer source. The final report additionally includes the complete output of the separately accepted audits.

```lean
theorem complexFibreGlobalChartAt_transition_hasDerivAt
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (p q : ComplexRationalPoint C σ) (z : ℂ) :
    letI := complexRationalPointTopology C σ
    let T := (complexFibreGlobalChartAt C σ hSmooth p).symm.trans
      (complexFibreGlobalChartAt C σ hSmooth q)
    z ∈ T.source → HasDerivAt (T : ℂ → ℂ) (deriv T z) z

theorem complexFibreGlobalChartAt_transition_localDbar
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (p q : ComplexRationalPoint C σ) (f : ℂ → ℂ) (z : ℂ) :
    letI := complexRationalPointTopology C σ
    let T := (complexFibreGlobalChartAt C σ hSmooth p).symm.trans
      (complexFibreGlobalChartAt C σ hSmooth q)
    z ∈ T.source → DifferentiableAt ℝ f (T z) →
      localDbar (f ∘ T) z = localDbar f (T z) * star (deriv T z)

theorem complexFibreGlobalChartAt_transition_localDbarForm
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (p q : ComplexRationalPoint C σ) (f : ℂ → ℂ) (z : ℂ) :
    letI := complexRationalPointTopology C σ
    let T := (complexFibreGlobalChartAt C σ hSmooth p).symm.trans
      (complexFibreGlobalChartAt C σ hSmooth q)
    z ∈ T.source → DifferentiableAt ℝ f (T z) →
      localDbarForm (f ∘ T) z =
        (localDbarForm f (T z)).comp (fderiv ℝ T z)
```

## Verification and original provenance

The accepted generic producer took 141.82 seconds with 1,610,473,472 bytes peak sampled RSS. Its separate plain four-query audit took 140.49 seconds and reports exactly `propext`, `Classical.choice`, and `Quot.sound` for each named declaration. The actual-fibre producer passed its first ordinary run in 145.80 seconds with 3,625,435,136 bytes peak sampled RSS. Its complete input checks before and after retained all nineteen historical project tuples, the generic producer and audit at their genuine original acceptance origins, their independently verified private barriers, and the full 10,018-module external view. Historical evidence is not relabeled as a fresh proof run.

The first generic source attempt is unaccepted history: a real-linearity rewrite order left an unsolved goal, with an unused simp argument and two sequencing warnings. The accepted repair applies the real-linear map rules before converting real scalar multiplication and removes the sequencing warnings; the public mathematical statements did not change. The original failed source, receipt, and log remain distinct from the accepted source and audit.

The first actual-fibre audit stopped at the ordinary 4.5 GiB RSS guard after 159.51 seconds, with strict process drain. It is unaccepted history and supplies no accepted three-query closure. A fresh, exact-source, single-use 7 GiB audit exception then passed in 153.04 seconds with 5,855,391,744 bytes peak sampled RSS, all three ordered standard-only closures, complete successful original-origin input checks before and after, and strict process drain. No concurrent helper was observed. That exception is now consumed; earlier exceptions remain consumed.

The first actual-source preservation preflight also remains explicitly unaccepted: the previous 8 MiB combined preservation cap stopped packing before any archive was created. The prospective 12 MiB cap applies only to the actual covariance producer, its audit, and this publication capsule. That operational change does not alter compiler acceptance.

The ordinary compiler profile is 4.5 GiB RSS, 8 GiB admission, 3.25 GiB live reserve, and 180 seconds. The successful final audit exception changed only its source-specific RSS ceiling to 7 GiB. The accompanying manifest records the exact accepted measurements, original receipt identities, artifact hashes, full pre/post results, and strict process drain. It also records the content hashes and independent readback hashes of each private source/audit archive. Public receipt files are explicitly labeled projections, with each original raw receipt's byte count and SHA256 plus a content-addressed private archive reference. Full raw receipts remain immutable in those private archives. Public source files and audit logs remain exact.

This checkpoint contains seven named declarations across the generic and actual-fibre modules. It establishes local scalar and literal one-form covariance on genuine full chart overlaps, retaining `hSmooth`. It does not construct a global form bundle or its gluing, a graded current complex, a global Dolbeault theorem, analytic torsion, or determinant realization. No full project build is claimed.

## Exact accepted audit output

### Generic covariance

```text
ArithCoh.Archimedean.dbarCoefficient_comp_complex_smul : ∀ (A : ℂ →L[ℝ] ℂ) (a : ℂ),
  ArithCoh.Archimedean.dbarCoefficient (A.comp (a • 1)) = ArithCoh.Archimedean.dbarCoefficient A * star a
'ArithCoh.Archimedean.dbarCoefficient_comp_complex_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
@ArithCoh.Archimedean.localDbar_comp_of_hasDerivAt : ∀ {f g : ℂ → ℂ} {z a : ℂ},
  DifferentiableAt ℝ f (g z) →
    HasDerivAt g a z → ArithCoh.Archimedean.localDbar (f ∘ g) z = ArithCoh.Archimedean.localDbar f (g z) * star a
'ArithCoh.Archimedean.localDbar_comp_of_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound]
ArithCoh.Archimedean.form01_comp_complex_smul : ∀ (b a : ℂ),
  (ArithCoh.Archimedean.form01 b).comp (a • 1) = ArithCoh.Archimedean.form01 (b * star a)
'ArithCoh.Archimedean.form01_comp_complex_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
@ArithCoh.Archimedean.localDbarForm_comp_of_hasDerivAt : ∀ {f g : ℂ → ℂ} {z a : ℂ},
  DifferentiableAt ℝ f (g z) →
    HasDerivAt g a z →
      ArithCoh.Archimedean.localDbarForm (f ∘ g) z = (ArithCoh.Archimedean.localDbarForm f (g z)).comp (fderiv ℝ g z)
'ArithCoh.Archimedean.localDbarForm_comp_of_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Actual full-chart specialization

```text
@ArithCoh.Archimedean.complexFibreGlobalChartAt_transition_hasDerivAt : ∀ {K : Type} [inst : Field K]
  [inst_1 : NumberField K] (C : ArithCoh.Curves.ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : AlgebraicGeometry.SmoothOfRelativeDimension 1 (ArithCoh.Archimedean.genericFibreMap C))
  (p q : ArithCoh.Archimedean.ComplexRationalPoint C σ) (z : ℂ),
  have T :=
    (ArithCoh.Archimedean.complexFibreGlobalChartAt C σ hSmooth p).symm.trans
      (ArithCoh.Archimedean.complexFibreGlobalChartAt C σ hSmooth q);
  z ∈ T.source → HasDerivAt (↑T) (deriv (↑T) z) z
'ArithCoh.Archimedean.complexFibreGlobalChartAt_transition_hasDerivAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
@ArithCoh.Archimedean.complexFibreGlobalChartAt_transition_localDbar : ∀ {K : Type} [inst : Field K]
  [inst_1 : NumberField K] (C : ArithCoh.Curves.ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : AlgebraicGeometry.SmoothOfRelativeDimension 1 (ArithCoh.Archimedean.genericFibreMap C))
  (p q : ArithCoh.Archimedean.ComplexRationalPoint C σ) (f : ℂ → ℂ) (z : ℂ),
  have T :=
    (ArithCoh.Archimedean.complexFibreGlobalChartAt C σ hSmooth p).symm.trans
      (ArithCoh.Archimedean.complexFibreGlobalChartAt C σ hSmooth q);
  z ∈ T.source →
    DifferentiableAt ℝ f (↑T z) →
      ArithCoh.Archimedean.localDbar (f ∘ ↑T) z = ArithCoh.Archimedean.localDbar f (↑T z) * star (deriv (↑T) z)
'ArithCoh.Archimedean.complexFibreGlobalChartAt_transition_localDbar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
@ArithCoh.Archimedean.complexFibreGlobalChartAt_transition_localDbarForm : ∀ {K : Type} [inst : Field K]
  [inst_1 : NumberField K] (C : ArithCoh.Curves.ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : AlgebraicGeometry.SmoothOfRelativeDimension 1 (ArithCoh.Archimedean.genericFibreMap C))
  (p q : ArithCoh.Archimedean.ComplexRationalPoint C σ) (f : ℂ → ℂ) (z : ℂ),
  have T :=
    (ArithCoh.Archimedean.complexFibreGlobalChartAt C σ hSmooth p).symm.trans
      (ArithCoh.Archimedean.complexFibreGlobalChartAt C σ hSmooth q);
  z ∈ T.source →
    DifferentiableAt ℝ f (↑T z) →
      ArithCoh.Archimedean.localDbarForm (f ∘ ↑T) z =
        (ArithCoh.Archimedean.localDbarForm f (↑T z)).comp (fderiv ℝ (↑T) z)
'ArithCoh.Archimedean.complexFibreGlobalChartAt_transition_localDbarForm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
