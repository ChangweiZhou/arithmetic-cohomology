# Smooth scalar Dolbeault families on actual complex-fibre charts

The smooth scalar producer and separate plain nine-query audit are accepted. Both phases have independently verified private preservation. The exact accepted audit output is reproduced below.

## Mathematical scope

This checkpoint adds nine theorems in `RequestProject/Archimedean/ComplexFibreSmoothScalarDolbeault.lean`. A genuinely global real-smooth scalar function yields smooth literal representatives on every actual chart target, smooth literal Dolbeault coefficients and continuous real-linear `(0,1)` forms, both full-overlap laws, and pointwise complex add/scalar linearity. These properties are derived, not supplied as compatibility or linearity assumptions.

The scalar regularity hypothesis is exactly `ContMDiff (modelWithCornersSelf ℝ ℂ) (modelWithCornersSelf ℝ ℂ) ∞ f`. The order is smooth, not analytic. Every statement retains `hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)`, the exact topology `complexRationalPointTopology C σ`, and the exact charted-space instance `complexFibreChartedSpace C σ hSmooth`. No additional `IsManifold` premise is introduced.

For an actual chart `φp`, the representative is the literal composition of `f` with `φp.symm`. Smoothness passes from the preferred chart at the represented point through the genuine analytic chart transition. Smoothness of the real Fréchet derivative and the continuous linear coefficient/form operations then gives smooth dependence of the local Dolbeault coefficient and `(0,1)` form on the chart point, including the operator-space norm on form values. Pointwise statements retain chart-target membership; the corresponding `ContDiffOn` statements cover the entire actual target.

For the full transition `T := φp.symm.trans φq`, every point of `T.source` satisfies the inherited coefficient law with `star (deriv T z)` and the literal form pullback law by `fderiv ℝ T z`. Additivity assumes global real smoothness of both input functions. Complex scalar multiplication uses `a : ℂ`. These are pointwise equalities of the actual chart forms on their targets. They do not bundle a global section space or a continuous global operator.

## Exact accepted evidence

The producer source is 11,637 bytes, SHA256 `64b8a6672f911594020099a23fff6f02dd21f77c06da7daeda2634133ddf967e`. The separate plain audit is 1,450 bytes, SHA256 `83bcad415a97d13c6d58341a4a89abcd3874cf3daf4951d7e33a572d4b177068`. The audit's historical preparation comment saying it was not yet run is retained byte-for-byte; its accepted execution is established by the later receipt and exact log described here.

The accepted producer receipt is 1,171,608 bytes, SHA256 `a74f67156fc88cb075046526a9505ec522677d038028e72589dd3888b2d04a40`. It completed at 2026-10-07 08:56:40.024874 UTC under the ordinary 4.5 GiB RSS profile, with 3,487,502,336 bytes peak sampled RSS and five accepted artifacts.

The accepted audit receipt is 1,199,203 bytes, SHA256 `b3df21e0e55b6bfcc5df8c9a0218b19a2c97449324a0ee1517f12929ac8182f6`. It completed at 2026-10-07 09:49:47.554843 UTC, with 5,816,389,632 bytes peak sampled RSS and two accepted artifacts. Its exact 8,165-byte log has SHA256 `b0c25abc249d6b8864b2506df71b531975c78c82a1af466e97089d61f3897244`. All nine ordered declarations have exactly `[propext, Classical.choice, Quot.sound]`; the complete exact types and axiom output are reproduced below.

Both accepted phases exited zero, passed both complete external input checks, had equal before/after input records, and finished with strict process drain and no remaining group members or zombies. No helper was observed. The inherited external view contains 10,018 modules and 108,623 files, with nineteen historical project tuples. Runtime, actual/generic covariance, scalar Dolbeault, and previous publication evidence retain their original acceptance origins. The import-membership preparation record, 35,766 bytes with SHA256 `d34dbf4d8b71ea682f63756c4ff9d10e7ea7ab9c26b70e6d7ceed3160f23eef6`, established direct import coverage only; it was not itself a compiler run or fresh full-byte input qualification.

The audit used the source-specific, single-use 7 GiB RSS scope, SHA256 `7cc4a1a82a471450453bfd44f78f87630b8a4bd5d2dcb1ce398426bee1125c1d`. Admission stayed at 8 GiB, live reserve at 3.25 GiB, and the child wall limit at 180 seconds. Its terminal-receipt capacity was 4 MiB, as was the original smooth-scalar capacity. The prospective total allowance was 5,570,560 bytes. The constructed serialization preflight, SHA256 `3dad39c9e618b0805b6d4ecd79cee44a6c029a72aab2803f6de7ccb9e6fd50b1`, tested up to 1,924,596 serialized bytes and was preparation evidence only. Original producer acceptance and ordinary limits were not modified; earlier exceptions were not reopened.

The earlier ordinary audit remains unaccepted. Its peak sampled RSS was 4,934,979,584 bytes, above the ordinary 4,831,838,208-byte ceiling. It stopped for `rss_limit`, drained strictly, and produced no accepted closure or artifact. Its empty log reported no mathematical proof error. The original 1,184,191-byte receipt has SHA256 `8ee07b49c3996444567a0f1fe73e73f944ed37d74608728c185303610a855cbc` and is retained separately from the successful audit.

## Preservation and publication boundary

The independently verified source archive is 528,951 bytes, SHA256 `906929941156457d368c23a81ee07c2c38755c6d5118521b2213bc4cb2679648`, with readback receipt SHA256 `65b243ac331361067a0cd4f2b15276b6dd44cd37f2d5a71ba702758995ede9a0`. The audit archive depends on this source archive for the already preserved exact sources and inherited evidence.

Public receipt and preparation records are clearly labeled compact projections. They retain original raw byte counts and SHA256 values, exact source identities, results, input-qualification hashes, artifact pins, and content-addressed private archive references. Exact public sources and audit logs are unchanged. Full raw receipts, rejected-attempt records, and operational history remain in the immutable private archives.

The checkpoint is additive to commit `bad8d7b0e34689653de095ecda57b4602d8be301`, tree `35a603ee17c7ce6053984697f0647500d0a29c83`. All 2,730 predecessor file leaves, including existing diagnostic logs, retain their original bytes. The target branch is `iteration-11-sparkie-internal-dolbeault-determinant`; main remains at `2777471f40eb178f82870062970658610d6c4ed6`.

This is a smooth compatible chart-family checkpoint. It does not construct a bundled global section space, a continuous global differential, coefficient-line gluing, compactly supported test sections, a graded current complex, integration, a determinant realization, or a global Dolbeault theorem. It makes no scalar-current square-zero assertion. No full project build is claimed.

The independently verified audit archive is 415084 bytes, SHA256 `a1e0d0db1142831fa93ea830070c3b85f706ab3df1fde8a809205ba3ca345765`; its readback receipt SHA256 is `4d3e4194599931b9a7b26a100591282f9b9a8807f10e0872727aedf467db1032`.

## Accepted measurements

smooth_scalar_dolbeault: 147.62221122399933 seconds; peak sampled RSS 3487502336 bytes. Exact limits, input hashes, artifact hashes and private barrier references are recorded in the manifest.

smooth_scalar_dolbeault_audit: 174.55917876499734 seconds; peak sampled RSS 5816389632 bytes. Exact limits, input hashes, artifact hashes and private barrier references are recorded in the manifest.

## Exact accepted audit output

```text
@ArithCoh.Archimedean.complexFibreScalarInChart_contDiffAt : ∀ {K : Type} [inst : Field K] [inst_1 : NumberField K]
  (C : ArithCoh.Curves.ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : AlgebraicGeometry.SmoothOfRelativeDimension 1 (ArithCoh.Archimedean.genericFibreMap C))
  (f : ArithCoh.Archimedean.ComplexRationalPoint C σ → ℂ) (p : ArithCoh.Archimedean.ComplexRationalPoint C σ) (z : ℂ),
  ContMDiff (modelWithCornersSelf ℝ ℂ) (modelWithCornersSelf ℝ ℂ) (↑⊤) f →
    z ∈ (ArithCoh.Archimedean.complexFibreGlobalChartAt C σ hSmooth p).target →
      ContDiffAt ℝ (↑⊤) (ArithCoh.Archimedean.complexFibreScalarInChart C σ hSmooth f p) z
'ArithCoh.Archimedean.complexFibreScalarInChart_contDiffAt' depends on axioms: [propext, Classical.choice, Quot.sound]
@ArithCoh.Archimedean.complexFibreScalarInChart_localDbar_contDiffAt : ∀ {K : Type} [inst : Field K]
  [inst_1 : NumberField K] (C : ArithCoh.Curves.ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : AlgebraicGeometry.SmoothOfRelativeDimension 1 (ArithCoh.Archimedean.genericFibreMap C))
  (f : ArithCoh.Archimedean.ComplexRationalPoint C σ → ℂ) (p : ArithCoh.Archimedean.ComplexRationalPoint C σ) (z : ℂ),
  ContMDiff (modelWithCornersSelf ℝ ℂ) (modelWithCornersSelf ℝ ℂ) (↑⊤) f →
    z ∈ (ArithCoh.Archimedean.complexFibreGlobalChartAt C σ hSmooth p).target →
      ContDiffAt ℝ (↑⊤)
        (ArithCoh.Archimedean.localDbar (ArithCoh.Archimedean.complexFibreScalarInChart C σ hSmooth f p)) z
'ArithCoh.Archimedean.complexFibreScalarInChart_localDbar_contDiffAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
@ArithCoh.Archimedean.complexFibreScalarDbarForm_contDiffAt : ∀ {K : Type} [inst : Field K] [inst_1 : NumberField K]
  (C : ArithCoh.Curves.ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : AlgebraicGeometry.SmoothOfRelativeDimension 1 (ArithCoh.Archimedean.genericFibreMap C))
  (f : ArithCoh.Archimedean.ComplexRationalPoint C σ → ℂ) (p : ArithCoh.Archimedean.ComplexRationalPoint C σ) (z : ℂ),
  ContMDiff (modelWithCornersSelf ℝ ℂ) (modelWithCornersSelf ℝ ℂ) (↑⊤) f →
    z ∈ (ArithCoh.Archimedean.complexFibreGlobalChartAt C σ hSmooth p).target →
      ContDiffAt ℝ (↑⊤) (ArithCoh.Archimedean.complexFibreScalarDbarForm C σ hSmooth f p) z
'ArithCoh.Archimedean.complexFibreScalarDbarForm_contDiffAt' depends on axioms: [propext, Classical.choice, Quot.sound]
@ArithCoh.Archimedean.complexFibreScalarInChart_localDbar_contDiffOn : ∀ {K : Type} [inst : Field K]
  [inst_1 : NumberField K] (C : ArithCoh.Curves.ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : AlgebraicGeometry.SmoothOfRelativeDimension 1 (ArithCoh.Archimedean.genericFibreMap C))
  (f : ArithCoh.Archimedean.ComplexRationalPoint C σ → ℂ) (p : ArithCoh.Archimedean.ComplexRationalPoint C σ),
  ContMDiff (modelWithCornersSelf ℝ ℂ) (modelWithCornersSelf ℝ ℂ) (↑⊤) f →
    ContDiffOn ℝ (↑⊤) (ArithCoh.Archimedean.localDbar (ArithCoh.Archimedean.complexFibreScalarInChart C σ hSmooth f p))
      (ArithCoh.Archimedean.complexFibreGlobalChartAt C σ hSmooth p).target
'ArithCoh.Archimedean.complexFibreScalarInChart_localDbar_contDiffOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
@ArithCoh.Archimedean.complexFibreScalarDbarForm_contDiffOn : ∀ {K : Type} [inst : Field K] [inst_1 : NumberField K]
  (C : ArithCoh.Curves.ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : AlgebraicGeometry.SmoothOfRelativeDimension 1 (ArithCoh.Archimedean.genericFibreMap C))
  (f : ArithCoh.Archimedean.ComplexRationalPoint C σ → ℂ) (p : ArithCoh.Archimedean.ComplexRationalPoint C σ),
  ContMDiff (modelWithCornersSelf ℝ ℂ) (modelWithCornersSelf ℝ ℂ) (↑⊤) f →
    ContDiffOn ℝ (↑⊤) (ArithCoh.Archimedean.complexFibreScalarDbarForm C σ hSmooth f p)
      (ArithCoh.Archimedean.complexFibreGlobalChartAt C σ hSmooth p).target
'ArithCoh.Archimedean.complexFibreScalarDbarForm_contDiffOn' depends on axioms: [propext, Classical.choice, Quot.sound]
@ArithCoh.Archimedean.complexFibreScalarInChart_localDbar_smooth_overlap : ∀ {K : Type} [inst : Field K]
  [inst_1 : NumberField K] (C : ArithCoh.Curves.ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : AlgebraicGeometry.SmoothOfRelativeDimension 1 (ArithCoh.Archimedean.genericFibreMap C))
  (f : ArithCoh.Archimedean.ComplexRationalPoint C σ → ℂ) (p q : ArithCoh.Archimedean.ComplexRationalPoint C σ) (z : ℂ),
  have T :=
    (ArithCoh.Archimedean.complexFibreGlobalChartAt C σ hSmooth p).symm.trans
      (ArithCoh.Archimedean.complexFibreGlobalChartAt C σ hSmooth q);
  ContMDiff (modelWithCornersSelf ℝ ℂ) (modelWithCornersSelf ℝ ℂ) (↑⊤) f →
    z ∈ T.source →
      ArithCoh.Archimedean.localDbar (ArithCoh.Archimedean.complexFibreScalarInChart C σ hSmooth f p) z =
        ArithCoh.Archimedean.localDbar (ArithCoh.Archimedean.complexFibreScalarInChart C σ hSmooth f q) (↑T z) *
          star (deriv (↑T) z)
'ArithCoh.Archimedean.complexFibreScalarInChart_localDbar_smooth_overlap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
@ArithCoh.Archimedean.complexFibreScalarDbarForm_smooth_overlap : ∀ {K : Type} [inst : Field K] [inst_1 : NumberField K]
  (C : ArithCoh.Curves.ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : AlgebraicGeometry.SmoothOfRelativeDimension 1 (ArithCoh.Archimedean.genericFibreMap C))
  (f : ArithCoh.Archimedean.ComplexRationalPoint C σ → ℂ) (p q : ArithCoh.Archimedean.ComplexRationalPoint C σ) (z : ℂ),
  have T :=
    (ArithCoh.Archimedean.complexFibreGlobalChartAt C σ hSmooth p).symm.trans
      (ArithCoh.Archimedean.complexFibreGlobalChartAt C σ hSmooth q);
  ContMDiff (modelWithCornersSelf ℝ ℂ) (modelWithCornersSelf ℝ ℂ) (↑⊤) f →
    z ∈ T.source →
      ArithCoh.Archimedean.complexFibreScalarDbarForm C σ hSmooth f p z =
        (ArithCoh.Archimedean.complexFibreScalarDbarForm C σ hSmooth f q (↑T z)).comp (fderiv ℝ (↑T) z)
'ArithCoh.Archimedean.complexFibreScalarDbarForm_smooth_overlap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
@ArithCoh.Archimedean.complexFibreScalarDbarForm_add : ∀ {K : Type} [inst : Field K] [inst_1 : NumberField K]
  (C : ArithCoh.Curves.ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : AlgebraicGeometry.SmoothOfRelativeDimension 1 (ArithCoh.Archimedean.genericFibreMap C))
  (f g : ArithCoh.Archimedean.ComplexRationalPoint C σ → ℂ) (p : ArithCoh.Archimedean.ComplexRationalPoint C σ) (z : ℂ),
  ContMDiff (modelWithCornersSelf ℝ ℂ) (modelWithCornersSelf ℝ ℂ) (↑⊤) f →
    ContMDiff (modelWithCornersSelf ℝ ℂ) (modelWithCornersSelf ℝ ℂ) (↑⊤) g →
      z ∈ (ArithCoh.Archimedean.complexFibreGlobalChartAt C σ hSmooth p).target →
        ArithCoh.Archimedean.complexFibreScalarDbarForm C σ hSmooth (f + g) p z =
          ArithCoh.Archimedean.complexFibreScalarDbarForm C σ hSmooth f p z +
            ArithCoh.Archimedean.complexFibreScalarDbarForm C σ hSmooth g p z
'ArithCoh.Archimedean.complexFibreScalarDbarForm_add' depends on axioms: [propext, Classical.choice, Quot.sound]
@ArithCoh.Archimedean.complexFibreScalarDbarForm_const_smul : ∀ {K : Type} [inst : Field K] [inst_1 : NumberField K]
  (C : ArithCoh.Curves.ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : AlgebraicGeometry.SmoothOfRelativeDimension 1 (ArithCoh.Archimedean.genericFibreMap C)) (a : ℂ)
  (f : ArithCoh.Archimedean.ComplexRationalPoint C σ → ℂ) (p : ArithCoh.Archimedean.ComplexRationalPoint C σ) (z : ℂ),
  ContMDiff (modelWithCornersSelf ℝ ℂ) (modelWithCornersSelf ℝ ℂ) (↑⊤) f →
    z ∈ (ArithCoh.Archimedean.complexFibreGlobalChartAt C σ hSmooth p).target →
      ArithCoh.Archimedean.complexFibreScalarDbarForm C σ hSmooth (a • f) p z =
        a • ArithCoh.Archimedean.complexFibreScalarDbarForm C σ hSmooth f p z
'ArithCoh.Archimedean.complexFibreScalarDbarForm_const_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
```
