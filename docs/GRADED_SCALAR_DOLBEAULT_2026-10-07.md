# Graded scalar Dolbeault complex on the actual complex curve

The graded scalar Dolbeault producer and separate plain twenty-query audit are accepted. Both accepted phases and the retained failure history have verified private preservation. The exact accepted audit output is reproduced below.

## Mathematical scope

The new source retains the actual chart-target scalar and coherent smooth
(0,1)-section modules. Degree zero to one is exactly the already checked
`complexFibreGlobalScalarDbar`. Degree one to two uses `localDbar01`, the
literal derivative-and-wedge expression on smooth representatives of the
input section's own extracted coefficient. The chosen representative is
not claimed linear; the resulting map is linear and independent of that
choice because actual anti-complex alternating real two-forms vanish on
the complex tangent line.

The degree-two carrier is first defined by anti-complex-linearity in both
tangent arguments, not by setting its elements to zero. Its vanishing,
smooth representatives, and actual overlap pullback coherence are proved.
The resulting standard `CochainComplex (ModuleCat ℂ) ℕ` is a scalar algebraic
section complex. Degree 0 is the actual smooth scalar module; degree 1 is
the coherent smooth (0,1) module; degree 2 is the genuine alternating
anti-complex (0,2) carrier, subsequently proved zero. Every degree at least
3 is an explicit zero module. No intrinsic higher-degree bundle construction
is asserted.

Assumptions remain explicit: a number field, projective flat relative
curve, complex embedding, actual rational-point topology, and
`hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)`.
No topology/continuity of global section spaces, line-valued differential,
current complex, cohomology comparison, torsion, Quillen metric, determinant
realization, Parshin integration, or full-project build is claimed.

## Exact accepted evidence and retained failures

Producer source: 15162 bytes, SHA256
`ae960ec47c53058caa887a87a23d4f113e3812650cd3c670c67bde59d5f3dec9`.
Audit source: 2929 bytes, SHA256
`24952c4bc73dba822d7ff2dd802507baaa95c55ee0d27631aa3ea8f78e30aa5a`.
Producer raw receipt: 1650142 bytes, SHA256
`a112481058bac278a1d95da4d1d786b85f9ba73296bcdf5935097a622281240d`.
Audit raw receipt: 1687334 bytes, SHA256
`4011602820eaac4b5aae67952f6e21c02957661dcc78c7ae72f78f390e30faa3`.
Both accepted runs exited zero, passed both full input qualifications and
strict process-group drain, and emitted the expected artifacts. The audit
printed all twenty exact public types and ordered named closures; every
closure uses exactly `propext`, `Classical.choice`, `Quot.sound`.

Producer sampled peak RSS: 3625168896 bytes; total guarded time:
171.4832046359952 seconds. Audit sampled peak RSS: 5665886208 bytes; total
guarded time: 194.85719537099067 seconds, including qualification. The
unchanged child limit was 180 seconds. The last audit child sample around
68.04 seconds is a sampled observation, not exact child runtime.

The audit alone used its already consumed exact-source twenty-query 7 GiB
RSS exception. Admission stayed 8 GiB, live reserve 3.25 GiB, metadata
128 MiB, receipt limit 4 MiB, and concurrent helpers were disallowed.
The ordinary 4.5 GiB profile and all prior exception scopes stayed unchanged.

The original producer failure remains unaccepted: receipt 1601161 bytes,
SHA256 `197bd49f3f5094fd5618147f27ae47366d13bdd47afe893872f3d615015dd128`,
Lean elaboration exit 1, no output artifacts. Its raw diagnostic log is
1284 bytes, SHA256
`7a90ec9d3f7380357a26cd3203c50fc0812a16868787377b1e6f30e44144b0bc`.
The ordinary audit RSS failure also remains unaccepted: receipt 1661252
bytes, SHA256
`c258ae6fefb36863c033f03ab69fc414742bc9852dc9c03e0c7e72e7f3cfd109`,
exit -15 at the RSS limit, sampled peak 5018320896 bytes, no output artifacts.
Its raw log is empty. Neither failure is used as proof acceptance.

Public JSON evidence is a compact, explicitly labelled projection, not a
new or original raw receipt. Full immutable raw receipt provenance is
identified by SHA256, byte count and private archive manifest; paths,
Library IDs and process/control identity metadata are excluded from Git.
The audit log below is exact and complete: 13273 bytes, SHA256
`e977c7da211ca3761fa0984d85658e5504a8872aa9257b1f5616c4f448bc38b6`.
The accepted producer log is exactly empty.

## Checkpoint and integration boundary

The additive predecessor is `d0b5a44f6c9ea8d86be2ebb833ade986f17e572a`,
tree `2e61dc68a713420460df2571d0ed0d0c6559f581`; all 2768 existing leaves
must survive unchanged. Main remains
`2777471f40eb178f82870062970658610d6c4ed6`. The intended new checkpoint
contains nine files, including `docs/PARSHIN_ARITHMETIC_INTEGRATION.md`.
That handoff requires one actual coefficient-sheaf adapter and equality of
actual determinant transports with tensor order and sign `(-1)^(r*q)`.
The Parshin ref, commit metadata and dependency files were independently
observed at 2026-10-07 19:44 UTC; the handoff records that verified full head.
This does not certify full source, a full build, or combined compatibility.
It authorizes no merge or overwrite of the Parshin branch.

Still missing are the 63-root coefficient extensions, line-valued Dolbeault
and cohomology comparison, graded-S6 Hermitian comparison, Quillen/Hodge
realization, Deligne pairing, individual Deligne–Riemann–Roch metric/error
maps, and a global cost bound. These remain separate integration work.

## Exact full audit output

```text
@ArithCoh.Archimedean.ComplexFibreChartTargetTwoFormFamily : {K : Type} →
  [inst : Field K] →
    [inst_1 : NumberField K] →
      (C : ArithCoh.Curves.ProjectiveFlatRelativeCurve K) →
        (K →+* ℂ) → AlgebraicGeometry.SmoothOfRelativeDimension 1 (ArithCoh.Archimedean.genericFibreMap C) → Type
'ArithCoh.Archimedean.ComplexFibreChartTargetTwoFormFamily' depends on axioms: [propext, Classical.choice, Quot.sound]
@ArithCoh.Archimedean.complexFibre02Submodule : {K : Type} →
  [inst : Field K] →
    [inst_1 : NumberField K] →
      (C : ArithCoh.Curves.ProjectiveFlatRelativeCurve K) →
        (σ : K →+* ℂ) →
          (hSmooth : AlgebraicGeometry.SmoothOfRelativeDimension 1 (ArithCoh.Archimedean.genericFibreMap C)) →
            Submodule ℂ (ArithCoh.Archimedean.ComplexFibreChartTargetTwoFormFamily C σ hSmooth)
'ArithCoh.Archimedean.complexFibre02Submodule' depends on axioms: [propext, Classical.choice, Quot.sound]
@ArithCoh.Archimedean.complexFibre02Submodule_eq_bot : ∀ {K : Type} [inst : Field K] [inst_1 : NumberField K]
  (C : ArithCoh.Curves.ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : AlgebraicGeometry.SmoothOfRelativeDimension 1 (ArithCoh.Archimedean.genericFibreMap C)),
  ArithCoh.Archimedean.complexFibre02Submodule C σ hSmooth = ⊥
'ArithCoh.Archimedean.complexFibre02Submodule_eq_bot' depends on axioms: [propext, Classical.choice, Quot.sound]
@ArithCoh.Archimedean.complexFibre02_smoothRepresentative : ∀ {K : Type} [inst : Field K] [inst_1 : NumberField K]
  (C : ArithCoh.Curves.ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : AlgebraicGeometry.SmoothOfRelativeDimension 1 (ArithCoh.Archimedean.genericFibreMap C))
  (form : ↥(ArithCoh.Archimedean.complexFibre02Submodule C σ hSmooth))
  (p : ArithCoh.Archimedean.ComplexRationalPoint C σ),
  ∃ F,
    ContDiffOn ℝ (↑⊤) F (ArithCoh.Archimedean.complexFibreGlobalChartAt C σ hSmooth p).target ∧
      ∀ (z : { z // z ∈ (ArithCoh.Archimedean.complexFibreGlobalChartAt C σ hSmooth p).target }), F ↑z = ↑form p z
'ArithCoh.Archimedean.complexFibre02_smoothRepresentative' depends on axioms: [propext, Classical.choice, Quot.sound]
@ArithCoh.Archimedean.complexFibre02_overlap : ∀ {K : Type} [inst : Field K] [inst_1 : NumberField K]
  (C : ArithCoh.Curves.ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : AlgebraicGeometry.SmoothOfRelativeDimension 1 (ArithCoh.Archimedean.genericFibreMap C))
  (form : ↥(ArithCoh.Archimedean.complexFibre02Submodule C σ hSmooth))
  (p q : ArithCoh.Archimedean.ComplexRationalPoint C σ) (z : ℂ),
  let φ := ArithCoh.Archimedean.complexFibreGlobalChartAt C σ hSmooth;
  let T := (φ p).symm.trans (φ q);
  ∀ (hz : z ∈ T.source), ↑form p ⟨z, ⋯⟩ = (↑form q ⟨↑T z, ⋯⟩).compContinuousLinearMap (fderiv ℝ (↑T) z)
'ArithCoh.Archimedean.complexFibre02_overlap' depends on axioms: [propext, Classical.choice, Quot.sound]
@ArithCoh.Archimedean.complexFibre01CoefficientRepresentative : {K : Type} →
  [inst : Field K] →
    [inst_1 : NumberField K] →
      (C : ArithCoh.Curves.ProjectiveFlatRelativeCurve K) →
        (σ : K →+* ℂ) →
          (hSmooth : AlgebraicGeometry.SmoothOfRelativeDimension 1 (ArithCoh.Archimedean.genericFibreMap C)) →
            ↥(ArithCoh.Archimedean.complexFibreCoherentSmooth01Submodule C σ hSmooth) →
              ArithCoh.Archimedean.ComplexRationalPoint C σ → ℂ → ℂ
'ArithCoh.Archimedean.complexFibre01CoefficientRepresentative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
@ArithCoh.Archimedean.complexFibre01CoefficientRepresentative_spec : ∀ {K : Type} [inst : Field K]
  [inst_1 : NumberField K] (C : ArithCoh.Curves.ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : AlgebraicGeometry.SmoothOfRelativeDimension 1 (ArithCoh.Archimedean.genericFibreMap C))
  (form : ↥(ArithCoh.Archimedean.complexFibreCoherentSmooth01Submodule C σ hSmooth))
  (p : ArithCoh.Archimedean.ComplexRationalPoint C σ),
  ContDiffOn ℝ (↑⊤) (ArithCoh.Archimedean.complexFibre01CoefficientRepresentative C σ hSmooth form p)
      (ArithCoh.Archimedean.complexFibreGlobalChartAt C σ hSmooth p).target ∧
    ∀ (z : { z // z ∈ (ArithCoh.Archimedean.complexFibreGlobalChartAt C σ hSmooth p).target }),
      ArithCoh.Archimedean.complexFibre01CoefficientRepresentative C σ hSmooth form p ↑z =
        (ArithCoh.Archimedean.complexFibre01Coefficient C σ hSmooth) form p z
'ArithCoh.Archimedean.complexFibre01CoefficientRepresentative_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
@ArithCoh.Archimedean.complexFibreGlobal01Dbar : {K : Type} →
  [inst : Field K] →
    [inst_1 : NumberField K] →
      (C : ArithCoh.Curves.ProjectiveFlatRelativeCurve K) →
        (σ : K →+* ℂ) →
          (hSmooth : AlgebraicGeometry.SmoothOfRelativeDimension 1 (ArithCoh.Archimedean.genericFibreMap C)) →
            ↥(ArithCoh.Archimedean.complexFibreCoherentSmooth01Submodule C σ hSmooth) →ₗ[ℂ]
              ↥(ArithCoh.Archimedean.complexFibre02Submodule C σ hSmooth)
'ArithCoh.Archimedean.complexFibreGlobal01Dbar' depends on axioms: [propext, Classical.choice, Quot.sound]
@ArithCoh.Archimedean.complexFibreGlobal01Dbar_apply : ∀ {K : Type} [inst : Field K] [inst_1 : NumberField K]
  (C : ArithCoh.Curves.ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : AlgebraicGeometry.SmoothOfRelativeDimension 1 (ArithCoh.Archimedean.genericFibreMap C))
  (form : ↥(ArithCoh.Archimedean.complexFibreCoherentSmooth01Submodule C σ hSmooth))
  (p : ArithCoh.Archimedean.ComplexRationalPoint C σ) (z : ℂ)
  (hz : z ∈ (ArithCoh.Archimedean.complexFibreGlobalChartAt C σ hSmooth p).target),
  ↑((ArithCoh.Archimedean.complexFibreGlobal01Dbar C σ hSmooth) form) p ⟨z, hz⟩ =
    ArithCoh.Archimedean.localDbar01 (ArithCoh.Archimedean.complexFibre01CoefficientRepresentative C σ hSmooth form p) z
'ArithCoh.Archimedean.complexFibreGlobal01Dbar_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
@ArithCoh.Archimedean.complexFibreGlobal01Dbar_apply_of_representative : ∀ {K : Type} [inst : Field K]
  [inst_1 : NumberField K] (C : ArithCoh.Curves.ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : AlgebraicGeometry.SmoothOfRelativeDimension 1 (ArithCoh.Archimedean.genericFibreMap C))
  (form : ↥(ArithCoh.Archimedean.complexFibreCoherentSmooth01Submodule C σ hSmooth))
  (p : ArithCoh.Archimedean.ComplexRationalPoint C σ) (a : ℂ → ℂ) (z : ℂ),
  ContDiffOn ℝ (↑⊤) a (ArithCoh.Archimedean.complexFibreGlobalChartAt C σ hSmooth p).target →
    (∀ (w : { w // w ∈ (ArithCoh.Archimedean.complexFibreGlobalChartAt C σ hSmooth p).target }),
        a ↑w = (ArithCoh.Archimedean.complexFibre01Coefficient C σ hSmooth) form p w) →
      ∀ (hz : z ∈ (ArithCoh.Archimedean.complexFibreGlobalChartAt C σ hSmooth p).target),
        ↑((ArithCoh.Archimedean.complexFibreGlobal01Dbar C σ hSmooth) form) p ⟨z, hz⟩ =
          ArithCoh.Archimedean.localDbar01 a z
'ArithCoh.Archimedean.complexFibreGlobal01Dbar_apply_of_representative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
@ArithCoh.Archimedean.complexFibreGlobal01Dbar_globalScalarDbar_apply : ∀ {K : Type} [inst : Field K]
  [inst_1 : NumberField K] (C : ArithCoh.Curves.ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : AlgebraicGeometry.SmoothOfRelativeDimension 1 (ArithCoh.Archimedean.genericFibreMap C))
  (f : ↥(ArithCoh.Archimedean.complexFibreSmoothScalarSubmodule C σ hSmooth))
  (p : ArithCoh.Archimedean.ComplexRationalPoint C σ) (z : ℂ)
  (hz : z ∈ (ArithCoh.Archimedean.complexFibreGlobalChartAt C σ hSmooth p).target),
  ↑((ArithCoh.Archimedean.complexFibreGlobal01Dbar C σ hSmooth)
          ((ArithCoh.Archimedean.complexFibreGlobalScalarDbar C σ hSmooth) f))
      p ⟨z, hz⟩ =
    ArithCoh.Archimedean.localDbar01
      (ArithCoh.Archimedean.localDbar (ArithCoh.Archimedean.complexFibreScalarInChart C σ hSmooth (↑f) p)) z
'ArithCoh.Archimedean.complexFibreGlobal01Dbar_globalScalarDbar_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
@ArithCoh.Archimedean.complexFibreGlobal01Dbar_eq_zero : ∀ {K : Type} [inst : Field K] [inst_1 : NumberField K]
  (C : ArithCoh.Curves.ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : AlgebraicGeometry.SmoothOfRelativeDimension 1 (ArithCoh.Archimedean.genericFibreMap C)),
  ArithCoh.Archimedean.complexFibreGlobal01Dbar C σ hSmooth = 0
'ArithCoh.Archimedean.complexFibreGlobal01Dbar_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
@ArithCoh.Archimedean.complexFibreGlobalScalarDbar_comp_Dbar01 : ∀ {K : Type} [inst : Field K] [inst_1 : NumberField K]
  (C : ArithCoh.Curves.ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : AlgebraicGeometry.SmoothOfRelativeDimension 1 (ArithCoh.Archimedean.genericFibreMap C)),
  ArithCoh.Archimedean.complexFibreGlobal01Dbar C σ hSmooth ∘ₗ
      ArithCoh.Archimedean.complexFibreGlobalScalarDbar C σ hSmooth =
    0
'ArithCoh.Archimedean.complexFibreGlobalScalarDbar_comp_Dbar01' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
@ArithCoh.Archimedean.complexFibreScalarDolbeaultObject : {K : Type} →
  [inst : Field K] →
    [inst_1 : NumberField K] →
      (C : ArithCoh.Curves.ProjectiveFlatRelativeCurve K) →
        (K →+* ℂ) →
          AlgebraicGeometry.SmoothOfRelativeDimension 1 (ArithCoh.Archimedean.genericFibreMap C) → ℕ → ModuleCat ℂ
'ArithCoh.Archimedean.complexFibreScalarDolbeaultObject' depends on axioms: [propext, Classical.choice, Quot.sound]
@ArithCoh.Archimedean.complexFibreScalarDolbeaultDifferential : {K : Type} →
  [inst : Field K] →
    [inst_1 : NumberField K] →
      (C : ArithCoh.Curves.ProjectiveFlatRelativeCurve K) →
        (σ : K →+* ℂ) →
          (hSmooth : AlgebraicGeometry.SmoothOfRelativeDimension 1 (ArithCoh.Archimedean.genericFibreMap C)) →
            (n : ℕ) →
              ArithCoh.Archimedean.complexFibreScalarDolbeaultObject C σ hSmooth n ⟶
                ArithCoh.Archimedean.complexFibreScalarDolbeaultObject C σ hSmooth (n + 1)
'ArithCoh.Archimedean.complexFibreScalarDolbeaultDifferential' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
@ArithCoh.Archimedean.complexFibreScalarDolbeaultDifferential_comp : ∀ {K : Type} [inst : Field K]
  [inst_1 : NumberField K] (C : ArithCoh.Curves.ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : AlgebraicGeometry.SmoothOfRelativeDimension 1 (ArithCoh.Archimedean.genericFibreMap C)) (n : ℕ),
  CategoryTheory.CategoryStruct.comp (ArithCoh.Archimedean.complexFibreScalarDolbeaultDifferential C σ hSmooth n)
      (ArithCoh.Archimedean.complexFibreScalarDolbeaultDifferential C σ hSmooth (n + 1)) =
    0
'ArithCoh.Archimedean.complexFibreScalarDolbeaultDifferential_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
@ArithCoh.Archimedean.complexFibreScalarDolbeaultComplex : {K : Type} →
  [inst : Field K] →
    [inst_1 : NumberField K] →
      (C : ArithCoh.Curves.ProjectiveFlatRelativeCurve K) →
        (K →+* ℂ) →
          AlgebraicGeometry.SmoothOfRelativeDimension 1 (ArithCoh.Archimedean.genericFibreMap C) →
            CochainComplex (ModuleCat ℂ) ℕ
'ArithCoh.Archimedean.complexFibreScalarDolbeaultComplex' depends on axioms: [propext, Classical.choice, Quot.sound]
@ArithCoh.Archimedean.complexFibreScalarDolbeaultComplex_d_zero_one : ∀ {K : Type} [inst : Field K]
  [inst_1 : NumberField K] (C : ArithCoh.Curves.ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : AlgebraicGeometry.SmoothOfRelativeDimension 1 (ArithCoh.Archimedean.genericFibreMap C)),
  (ArithCoh.Archimedean.complexFibreScalarDolbeaultComplex C σ hSmooth).d 0 1 =
    ModuleCat.ofHom (ArithCoh.Archimedean.complexFibreGlobalScalarDbar C σ hSmooth)
'ArithCoh.Archimedean.complexFibreScalarDolbeaultComplex_d_zero_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
@ArithCoh.Archimedean.complexFibreScalarDolbeaultComplex_d_one_two : ∀ {K : Type} [inst : Field K]
  [inst_1 : NumberField K] (C : ArithCoh.Curves.ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : AlgebraicGeometry.SmoothOfRelativeDimension 1 (ArithCoh.Archimedean.genericFibreMap C)),
  (ArithCoh.Archimedean.complexFibreScalarDolbeaultComplex C σ hSmooth).d 1 2 =
    ModuleCat.ofHom (ArithCoh.Archimedean.complexFibreGlobal01Dbar C σ hSmooth)
'ArithCoh.Archimedean.complexFibreScalarDolbeaultComplex_d_one_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
@ArithCoh.Archimedean.complexFibreScalarDolbeaultComplex_isZero : ∀ {K : Type} [inst : Field K] [inst_1 : NumberField K]
  (C : ArithCoh.Curves.ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : AlgebraicGeometry.SmoothOfRelativeDimension 1 (ArithCoh.Archimedean.genericFibreMap C)) (n : ℕ),
  CategoryTheory.Limits.IsZero ((ArithCoh.Archimedean.complexFibreScalarDolbeaultComplex C σ hSmooth).X (n + 2))
'ArithCoh.Archimedean.complexFibreScalarDolbeaultComplex_isZero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
