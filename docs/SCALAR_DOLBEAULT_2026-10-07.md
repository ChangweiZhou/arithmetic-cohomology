# Scalar Dolbeault compatibility on actual complex-fibre charts

The corrected scalar producer and its separate plain seven-query audit are checked. The producer used the ordinary profile; the audit used the fresh exact-source single-use scalar 7 GiB exception. Both phases have independently verified private preservation. The exact accepted audit output is reproduced below.

## Mathematical scope

The checkpoint has two definitions and five theorems in `RequestProject/Archimedean/ComplexFibreScalarDolbeault.lean`. It constructs the local representatives of one global scalar function and derives compatibility of their literal Dolbeault one-forms. The separate accepted audit printed exactly `propext`, `Classical.choice`, and `Quot.sound` for all seven named closures. Its complete actual output is reproduced below.

For a global function `f : ComplexRationalPoint C σ → ℂ`, its representative in a fixed actual chart is composition with that chart's inverse. For the genuine full transition `T` from one chart to another, the representatives agree as germs at every `z ∈ T.source`. This uses openness of the actual transition source and the chart inverse law; compatibility is derived from the single global function.

The topology remains `complexRationalPointTopology C σ`. The differentiability and overlap statements explicitly install `complexFibreChartedSpace C σ hSmooth` and retain the geometric assumption `hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)`. Standard global real differentiability is expressed by `MDifferentiable (modelWithCornersSelf ℝ ℂ) (modelWithCornersSelf ℝ ℂ) f`. It yields real differentiability of each representative throughout that chart's target, using the preferred chart at the represented point and the genuine analytic transition.

Combining germ equality with the previously checked actual-chart Wirtinger covariance gives the scalar coefficient transformation by `star (deriv T z)`. The associated literal continuous real-linear `(0,1)` forms agree under pullback by `fderiv ℝ T z`. The source also states their anti-complex-linearity in the tangent argument. These forms constitute a compatible chartwise family for the given scalar function.

## Evidence and failed-source history

The corrected producer source is pinned at SHA256 `5cf0ddf5368a94f7754e8e41e11dd69e85f8bd815eb4afe7556118c61db5e2c3`, 9,426 bytes. The separate plain audit source is pinned at SHA256 `d89890cc4be8d2d316fa2917cd85756430daaf1d4ebea333970dadeb615cb149`, 1,043 bytes. These source identities alone are not proof acceptance.

The initial producer source, SHA256 `c3ee03fc1d7c8f2e13e63e9c7ba787bdff4db9ad6b418808dfa573eedc7b73fe`, remains explicitly unaccepted. Its run reported `Function expected` at a projection-chain line break. Its original source, failed receipt, and log must remain separate from the corrected source and any subsequently accepted evidence. The failed receipt's raw SHA256 is `6e41636940227f4d93c4cd4d58342a36b897b00269373199819088789de51927`.

The first separate seven-query audit stopped at the ordinary 4.5 GiB RSS guard, with strict process drain and no accepted audit closure or output artifact. Its original raw receipt SHA256 is `2e2e13a995cf028a34ed909e6179e927009f24dce4d56eb128a58f81450587b2`. This failed audit remains distinct from both the failed initial producer and the later successful audit.

The first scalar 7 GiB attempt printed all seven declarations and produced two artifacts, but final receipt serialization exceeded its 1 MiB cap. No complete terminal receipt, terminal child exit, or full before/after result was recovered. It remains unaccepted. Its exact terminal tool trace, one-use claim, log, old artifact hashes, and other surviving records are preserved in the audit archive and described by an explicitly labeled operational-history projection. No failed receipt has been invented. Identical log or artifact bytes do not transfer acceptance from the later successful attempt.

The accepted producer receipt is 1,027,026 bytes, SHA256 `e1dc9833da2849bd2849a2c49a2378e74b6bd13b19d570511708acfde3d121c3`. It passed under the ordinary 4.5 GiB profile, in 161.5500697729949 seconds total with 3,592,482,816 bytes peak sampled RSS and five artifacts. The accepted audit receipt is 1,052,688 bytes, SHA256 `4c370fb980b51885240c0e3479a8948813a1a01b744c1815f27ea44a8dc0b302`. The audit took 186.94170247399597 seconds total, including complete input checks, with 5,699,129,344 bytes peak sampled RSS. The child limit remained 180 seconds. The child exited zero; all ordered closures and complete input checks passed, before/after records matched, no helper was observed, and strict process drain left no group members or zombies.

The fresh exact scalar scope is SHA256 `9700a5c87ad6403afe34de86041873ac7a5d3c7e79d85bcc1770e5a8384142d4`. It prospectively set this audit's RSS ceiling to 7 GiB and terminal-receipt capacity to 4 MiB, retaining 8 GiB admission and 3.25 GiB live reserve, with fresh paths for its two audit artifacts. The full reserved allowance was 5,570,560 bytes. Its constructed serialization preflight, SHA256 `b6f576c89af634a8cf1fe1768d6ee42ce6672c2814ec5bab6d53c0176d6e4131`, passed with a maximum tested serialization of 1,779,395 bytes. That preflight is preparation evidence, not proof acceptance or a reconstruction of the lost receipt. The original producer acceptance metadata and ordinary controls remain unchanged; earlier exceptions were not reopened.

Both phases have independent private readback verification. The source archive is 741,035 bytes, SHA256 `2f16cb01f8c209959f94fdc3b6bd0cc7767583818d4fb99fb9c0bf0daa8e35b9`, with readback receipt SHA256 `c5f8c628e5386139416e8d27b6cc3a12f8d897c98dde065652a5c96c515bdf03`. The audit archive is 421,049 bytes, SHA256 `e293df9f575666bf389f89959cb0dfcc3f9100f15f79a5bdd2d011ae83d3aad7`, with readback receipt SHA256 `0224c43f478d5792c8f6488e62bb86bb4d25d28c20fe2c2c9cd13286c40fafa1`. The audit archive depends on the source archive for the already preserved exact sources and inherited chain.

The source import-membership preparation report is pinned at SHA256 `40fc6f76a1a5f505f7cc4d6e7248cfcc628bcd1241b00c6a124a574507403c6e`. Its membership-only result records that the direct external imports are already covered by the inherited actual-chart import view. It neither reruns the compiler nor rehashes all current artifact bytes. Complete phase qualification retains the existing runtime, all nineteen historical project tuples, and the actual and generic covariance tuples at their genuine original acceptance origins.

Public receipts and preparation/history records are explicitly labeled projections. They retain each original raw record's byte count and SHA256, result/input/source/output hashes where applicable, and content-addressed private-archive restoration references. Full raw receipts and operational identities stay private. Public sources and audit logs remain exact. The publication is additive to the covariance predecessor and preserves its twenty checkpoint files.

This checkpoint does not construct a global form bundle, coefficient-line gluing, a graded current complex, a global Dolbeault theorem, analytic torsion, or a determinant realization. No full project build is claimed.

## Accepted measurements

scalar_dolbeault: 161.5500697729949 seconds; peak sampled RSS 3592482816 bytes. Exact limits, input hashes, artifact hashes and private barrier references are recorded in the manifest.

scalar_dolbeault_audit: 186.94170247399597 seconds; peak sampled RSS 5699129344 bytes. Exact limits, input hashes, artifact hashes and private barrier references are recorded in the manifest.

## Exact accepted audit output

```text
@ArithCoh.Archimedean.complexFibreScalarInChart : {K : Type} →
  [inst : Field K] →
    [inst_1 : NumberField K] →
      (C : ArithCoh.Curves.ProjectiveFlatRelativeCurve K) →
        (σ : K →+* ℂ) →
          AlgebraicGeometry.SmoothOfRelativeDimension 1 (ArithCoh.Archimedean.genericFibreMap C) →
            (ArithCoh.Archimedean.ComplexRationalPoint C σ → ℂ) → ArithCoh.Archimedean.ComplexRationalPoint C σ → ℂ → ℂ
'ArithCoh.Archimedean.complexFibreScalarInChart' depends on axioms: [propext, Classical.choice, Quot.sound]
@ArithCoh.Archimedean.complexFibreScalarInChart_transition_eventuallyEq : ∀ {K : Type} [inst : Field K]
  [inst_1 : NumberField K] (C : ArithCoh.Curves.ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : AlgebraicGeometry.SmoothOfRelativeDimension 1 (ArithCoh.Archimedean.genericFibreMap C))
  (f : ArithCoh.Archimedean.ComplexRationalPoint C σ → ℂ) (p q : ArithCoh.Archimedean.ComplexRationalPoint C σ) (z : ℂ),
  have T :=
    (ArithCoh.Archimedean.complexFibreGlobalChartAt C σ hSmooth p).symm.trans
      (ArithCoh.Archimedean.complexFibreGlobalChartAt C σ hSmooth q);
  z ∈ T.source →
    ArithCoh.Archimedean.complexFibreScalarInChart C σ hSmooth f p =ᶠ[nhds z]
      ArithCoh.Archimedean.complexFibreScalarInChart C σ hSmooth f q ∘ ↑T
'ArithCoh.Archimedean.complexFibreScalarInChart_transition_eventuallyEq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
@ArithCoh.Archimedean.complexFibreScalarInChart_differentiableAt : ∀ {K : Type} [inst : Field K]
  [inst_1 : NumberField K] (C : ArithCoh.Curves.ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : AlgebraicGeometry.SmoothOfRelativeDimension 1 (ArithCoh.Archimedean.genericFibreMap C))
  (f : ArithCoh.Archimedean.ComplexRationalPoint C σ → ℂ) (p : ArithCoh.Archimedean.ComplexRationalPoint C σ) (z : ℂ),
  MDifferentiable (modelWithCornersSelf ℝ ℂ) (modelWithCornersSelf ℝ ℂ) f →
    z ∈ (ArithCoh.Archimedean.complexFibreGlobalChartAt C σ hSmooth p).target →
      DifferentiableAt ℝ (ArithCoh.Archimedean.complexFibreScalarInChart C σ hSmooth f p) z
'ArithCoh.Archimedean.complexFibreScalarInChart_differentiableAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
@ArithCoh.Archimedean.complexFibreScalarInChart_localDbar_overlap : ∀ {K : Type} [inst : Field K]
  [inst_1 : NumberField K] (C : ArithCoh.Curves.ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : AlgebraicGeometry.SmoothOfRelativeDimension 1 (ArithCoh.Archimedean.genericFibreMap C))
  (f : ArithCoh.Archimedean.ComplexRationalPoint C σ → ℂ) (p q : ArithCoh.Archimedean.ComplexRationalPoint C σ) (z : ℂ),
  have T :=
    (ArithCoh.Archimedean.complexFibreGlobalChartAt C σ hSmooth p).symm.trans
      (ArithCoh.Archimedean.complexFibreGlobalChartAt C σ hSmooth q);
  MDifferentiable (modelWithCornersSelf ℝ ℂ) (modelWithCornersSelf ℝ ℂ) f →
    z ∈ T.source →
      ArithCoh.Archimedean.localDbar (ArithCoh.Archimedean.complexFibreScalarInChart C σ hSmooth f p) z =
        ArithCoh.Archimedean.localDbar (ArithCoh.Archimedean.complexFibreScalarInChart C σ hSmooth f q) (↑T z) *
          star (deriv (↑T) z)
'ArithCoh.Archimedean.complexFibreScalarInChart_localDbar_overlap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
@ArithCoh.Archimedean.complexFibreScalarDbarForm : {K : Type} →
  [inst : Field K] →
    [inst_1 : NumberField K] →
      (C : ArithCoh.Curves.ProjectiveFlatRelativeCurve K) →
        (σ : K →+* ℂ) →
          AlgebraicGeometry.SmoothOfRelativeDimension 1 (ArithCoh.Archimedean.genericFibreMap C) →
            (ArithCoh.Archimedean.ComplexRationalPoint C σ → ℂ) →
              ArithCoh.Archimedean.ComplexRationalPoint C σ → ℂ → ℂ →L[ℝ] ℂ
'ArithCoh.Archimedean.complexFibreScalarDbarForm' depends on axioms: [propext, Classical.choice, Quot.sound]
@ArithCoh.Archimedean.complexFibreScalarDbarForm_antilinear : ∀ {K : Type} [inst : Field K] [inst_1 : NumberField K]
  (C : ArithCoh.Curves.ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : AlgebraicGeometry.SmoothOfRelativeDimension 1 (ArithCoh.Archimedean.genericFibreMap C))
  (f : ArithCoh.Archimedean.ComplexRationalPoint C σ → ℂ) (p : ArithCoh.Archimedean.ComplexRationalPoint C σ) (z v : ℂ),
  (ArithCoh.Archimedean.complexFibreScalarDbarForm C σ hSmooth f p z) (Complex.I * v) =
    -Complex.I * (ArithCoh.Archimedean.complexFibreScalarDbarForm C σ hSmooth f p z) v
'ArithCoh.Archimedean.complexFibreScalarDbarForm_antilinear' depends on axioms: [propext, Classical.choice, Quot.sound]
@ArithCoh.Archimedean.complexFibreScalarDbarForm_overlap : ∀ {K : Type} [inst : Field K] [inst_1 : NumberField K]
  (C : ArithCoh.Curves.ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : AlgebraicGeometry.SmoothOfRelativeDimension 1 (ArithCoh.Archimedean.genericFibreMap C))
  (f : ArithCoh.Archimedean.ComplexRationalPoint C σ → ℂ) (p q : ArithCoh.Archimedean.ComplexRationalPoint C σ) (z : ℂ),
  have T :=
    (ArithCoh.Archimedean.complexFibreGlobalChartAt C σ hSmooth p).symm.trans
      (ArithCoh.Archimedean.complexFibreGlobalChartAt C σ hSmooth q);
  MDifferentiable (modelWithCornersSelf ℝ ℂ) (modelWithCornersSelf ℝ ℂ) f →
    z ∈ T.source →
      ArithCoh.Archimedean.complexFibreScalarDbarForm C σ hSmooth f p z =
        (ArithCoh.Archimedean.complexFibreScalarDbarForm C σ hSmooth f q (↑T z)).comp (fderiv ℝ (↑T) z)
'ArithCoh.Archimedean.complexFibreScalarDbarForm_overlap' depends on axioms: [propext, Classical.choice, Quot.sound]
```
