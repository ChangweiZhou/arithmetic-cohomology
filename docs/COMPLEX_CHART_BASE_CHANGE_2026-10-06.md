# Actual complex-chart base change

2026-10-06 UTC. Branch `iteration-11-sparkie-internal-dolbeault-determinant`.
Published predecessor `5f8597c27a897a555161fec0935129a2b6d33a2d`, after checked
S6 `e1af08190c8834e0d0b8c28a7532f9c060ae628b`.

## Acceptance status: checked bounded three-module cohort

**Two implementation modules and one plain audit passed, with 30 checked type
displays and 30 named standard-only axiom closures.** Both implementations
passed the unchanged ordinary guard. The exact-source audit passed a freshly
approved one-use 7 GiB allowance, peaking at 6,492,729,344 bytes and draining
its owned process group at 09:42:22.645063 UTC. All three accepted logs are
warning-free. The allowance is consumed and permits no retry.

The failed first tensor proof and failed ordinary audit remain failed attempts.
The new completion verifier requires exact reconciliation of all three accepted
source/input/artifact tuples, both failures, all five complete consumer-specific external brackets,
the separately ordered type and closure inventories, and all eleven frozen
predecessor manifests. No full-repository build or CI result is claimed.

The bounded result constructs the actual restricted complex-fibre cartesian
square, its affine tensor-product spectrum, both projection identities, and
the corresponding section-algebra equivalence using the existing geometric
complex scalar action. Actual pulled-back projective coordinate ratios
therefore generate that algebra. There is no new smoothness or dimension
hypothesis, no assumed chart or generation conclusion, and no Proj base-change
shortcut. Analytic compactness remains open.

## 1. Exact geometric objects and scalar actions

The two implementations are
[`ComplexFibreChartTensor`](../RequestProject/Archimedean/ComplexFibreChartTensor.lean)
and
[`ComplexFibreChartSections`](../RequestProject/Archimedean/ComplexFibreChartSections.lean).
Their public declarations are in `ArithCoh.Archimedean`, with ambient binders
`{K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K)`
and `(σ : K →+* ℂ)`. Let `i : Fin (C.dimension + 1)`.

Write `R = 𝓞 K`, `U = C.curveStandardOpen i`, `B = Γ(C.X,U)`,
`Xσ = complexFibre C σ`, and `V = complexFibreCurveChartOpen C σ i`.
The arithmetic action on `ℂ` is the actual restricted embedding
`β = σ.comp (algebraMap (𝓞 K) K)`. The action on `B` is the actual
`C.curveChartScalar i`, already constructed from `C.f` and restriction.
The relevant source definitions are exactly:

    def complexFibreChartComplexAlgebra : Algebra (𝓞 K) ℂ :=
      (σ.comp (algebraMap (𝓞 K) K)).toAlgebra

    def complexFibreCurveChartAlgebra (i : Fin (C.dimension + 1)) :
        Algebra (𝓞 K) Γ(C.X, C.curveStandardOpen i) :=
      (C.curveChartScalar i).toAlgebra

    def complexFibreCurveChartOpen (i : Fin (C.dimension + 1)) :
        (complexFibre C σ).Opens :=
      complexFibreι C σ ⁻¹ᵁ C.curveStandardOpen i

    abbrev complexFibreCurveChartTensor (i : Fin (C.dimension + 1)) : Type :=
      letI : Algebra (𝓞 K) ℂ := complexFibreChartComplexAlgebra σ
      letI : Algebra (𝓞 K) Γ(C.X, C.curveStandardOpen i) :=
        complexFibreCurveChartAlgebra C i
      ℂ ⊗[𝓞 K] Γ(C.X, C.curveStandardOpen i)

Thus `V` is the fixed inverse image under the existing actual `complexFibreι`.
`complexFibreCurveChartOpen_eq_projective_preimage` proves it is also the
inverse image of the ambient standard open under
`complexFibreι C σ ≫ C.embedding`.

The existing curve structure retains its flatness and `relDimOne` fields.
This argument adds neither a smoothness assumption nor a dimension assumption;
it uses the accepted original-curve affineness and generation theorems, whose
closed-immersion and structural-map hypotheses are already discharged for this
same input. No new manifold structure is asserted.

## 2. Cartesian restriction, spectrum, and both projections

`complexFibre_isPullback` proves the actual iterated fibre is cartesian over
the original arithmetic curve, using its existing `complexFibreDirectIso`
and both existing projection identities. `curveChartScalar_spec` identifies
the spectrum of the actual chart scalar map with
`(C.curveStandardOpen_isAffine i).fromSpec ≫ C.f`.

The restricted square is the exact theorem:

    theorem complexFibreCurveChart_isPullback (i : Fin (C.dimension + 1)) :
        IsPullback (complexFibreι C σ ∣_ C.curveStandardOpen i)
          ((complexFibreCurveChartOpen C σ i).ι ≫ complexFibreMap C σ)
          ((C.curveStandardOpen i).ι ≫ C.f) (complexArithmeticBaseMap K σ)

Its proof pastes the canonical restriction pullback square with the proved
arithmetic square. `complexFibreCurveChart_tensor_isPullback` then flips the
factors, identifies the original chart with `Spec B`, and identifies both
arithmetic structure maps with their actual scalar ring homomorphisms.
This places `ℂ` first and `B` second in the tensor convention.

The resulting source type is:

    def complexFibreCurveChartTensorIso (i : Fin (C.dimension + 1)) :
        letI : Algebra (𝓞 K) ℂ := complexFibreChartComplexAlgebra σ
        letI : Algebra (𝓞 K) Γ(C.X, C.curveStandardOpen i) :=
          complexFibreCurveChartAlgebra C i
        (complexFibreCurveChartOpen C σ i).toScheme ≅
          Spec (CommRingCat.of (complexFibreCurveChartTensor C σ i))

The isomorphism is constructed from the proved cartesian square's
`isoPullback` and Mathlib's `pullbackSpecIso`; it is not a supplied field or
hypothesis. If `ψ` denotes it, the two exact geometric identities are:

- `ψ.hom ≫ Spec.map (CommRingCat.ofHom includeLeftRingHom) =
  V.ι ≫ complexFibreMap C σ`.
- `ψ.hom ≫ Spec.map (CommRingCat.ofHom includeRight.toRingHom) =
  (complexFibreι C σ ∣_ U) ≫ (C.curveStandardOpen_isAffine i).isoSpec.hom`.

The fully elaborated types are checked under the names
`complexFibreCurveChartTensorIso_hom_left` and
`complexFibreCurveChartTensorIso_hom_right`; both generated `_assoc` lemmas
are separately audited. `complexFibreCurveChart_isAffineOpen` derives
`IsAffineOpen V` from this constructed spectrum isomorphism.

## 3. Actual sections, existing complex scalars, and literal ratios

`complexFibreCurveChartSectionRingEquiv` has direction
`ℂ ⊗[𝓞 K] B ≃+* Γ(Xσ,V)`. It is constructed by composing `ΓSpecIso.symm`,
the global-section functor applied to the opposite of the actual chart
isomorphism, and `V.topIso`. Its `_apply` theorem exposes this literal
section pullback. No scalar action is defined by transporting along it.

The two proved inclusion formulas, for `c : ℂ` and `b : B`, are:

- `complexFibreCurveChartSectionRingEquiv C σ i (c ⊗ₜ[𝓞 K] 1) =
  affineSectionScalarMap (complexFibreMap C σ) V c`.
- `complexFibreCurveChartSectionRingEquiv C σ i (1 ⊗ₜ[𝓞 K] b) =
  (complexFibreι C σ).app U b`.

The left formula uses the already accepted geometric scalar map. Consequently
its `commutes'` proof upgrades the same ring equivalence to exactly:

    def complexFibreCurveChartSectionAlgEquiv :
        letI := complexFibreChartComplexAlgebra σ
        letI := complexFibreCurveChartAlgebra C i
        letI := affineSectionAlgebra (complexFibreMap C σ)
          (complexFibreCurveChartOpen C σ i)
        complexFibreCurveChartTensor C σ i ≃ₐ[ℂ]
          Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i)

The `_apply` theorem confirms that this algebra equivalence has exactly the
underlying section-ring map. Three private helpers establish `ΓSpecIso.inv`
naturality, the open inclusion's `appTop`/`topIso` identity, and the restricted
morphism's `appTop`/actual `app` identity. Their dependencies occur in the
public declarations' audited axiom closures; no separately named private
closure inventory is claimed.

The new coordinate section is literally:

    def complexFibreCurveCoordinateSection (j : Fin (C.dimension + 1)) :
        Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i) :=
      (complexFibreι C σ).app (C.curveStandardOpen i) (C.curveCoordinateSection i j)

`complexFibreCurveCoordinateSection_eq_composite` identifies this section
with direct pullback of the accepted ambient `X_j / X_i` section along
`complexFibreι C σ ≫ C.embedding`. The tensor-coordinate theorem proves
that the actual algebra equivalence sends
`1 ⊗ₜ[𝓞 K] C.curveCoordinateSection i j` to this literal section.

Finally the endpoint is exactly:

    theorem complexFibreCurveCoordinateSection_adjoin_top :
        letI := affineSectionAlgebra (complexFibreMap C σ)
          (complexFibreCurveChartOpen C σ i)
        Algebra.adjoin ℂ (Set.range (complexFibreCurveCoordinateSection C σ i)) = ⊤

Its proof applies `Algebra.TensorProduct.adjoin_one_tmul_image_eq_top` to
the accepted `C.curveCoordinateSection_adjoin_top i`, identifies the image
generators by the proved coordinate formula, and transports generation
through the proved algebra equivalence. Generation is derived for the actual
section algebra and its independently fixed geometric scalars.

## 4. Ordered checked types and named axiom closures

The plain
[`ComplexFibreChartSectionsAudit`](../RequestProject/Archimedean/ComplexFibreChartSectionsAudit.lean)
imports only `ComplexFibreChartSections` and has no `module` header. Its
separately ordered `#check @...` and `#print axioms ...` inventories each
contain these 30 distinct targets:

1. `ArithCoh.Archimedean.complexFibreChartComplexAlgebra`
2. `ArithCoh.Archimedean.complexFibreCurveChartAlgebra`
3. `ArithCoh.Archimedean.complexFibreCurveChartOpen`
4. `ArithCoh.Archimedean.complexFibreCurveChartOpen_eq_projective_preimage`
5. `ArithCoh.Archimedean.complexFibreCurveChartTensor`
6. `ArithCoh.Archimedean.complexFibre_isPullback`
7. `ArithCoh.Archimedean.curveChartScalar_spec`
8. `ArithCoh.Archimedean.complexFibreCurveChart_isPullback`
9. `ArithCoh.Archimedean.complexFibreCurveChart_tensor_isPullback`
10. `ArithCoh.Archimedean.complexFibreCurveChartTensorIso`
11. `ArithCoh.Archimedean.complexFibreCurveChartTensorIso_hom_left`
12. `ArithCoh.Archimedean.complexFibreCurveChartTensorIso_hom_left_assoc`
13. `ArithCoh.Archimedean.complexFibreCurveChartTensorIso_hom_right`
14. `ArithCoh.Archimedean.complexFibreCurveChartTensorIso_hom_right_assoc`
15. `ArithCoh.Archimedean.complexFibreCurveChart_isAffineOpen`
16. `ArithCoh.Archimedean.complexFibreCurveChartSectionRingEquiv`
17. `ArithCoh.Archimedean.complexFibreCurveChartSectionRingEquiv_apply`
18. `ArithCoh.Archimedean.complexFibreCurveChartSectionRingEquiv_includeLeft`
19. `ArithCoh.Archimedean.complexFibreCurveChartSectionRingEquiv_includeRight`
20. `ArithCoh.Archimedean.complexFibreCurveChartSectionAlgEquiv`
21. `ArithCoh.Archimedean.complexFibreCurveChartSectionAlgEquiv_apply`
22. `ArithCoh.Archimedean.complexFibreCurveCoordinateSection`
23. `ArithCoh.Archimedean.complexFibreCurveCoordinateSection_eq_composite`
24. `ArithCoh.Archimedean.complexFibreCurveChartSectionAlgEquiv_one_tmul_coordinate`
25. `ArithCoh.Archimedean.complexFibreCurveCoordinateSection_adjoin_top`
26. `ArithCoh.Archimedean.affineSectionScalarMap`
27. `ArithCoh.Archimedean.affineSectionAlgebra`
28. `ArithCoh.Curves.ProjectiveFlatRelativeCurve.curveCoordinateSection_adjoin_top`
29. `AlgebraicGeometry.Scheme.ΓSpecIso_inv_naturality`
30. `Algebra.TensorProduct.adjoin_one_tmul_image_eq_top`


Targets 1–25 are new public declarations, including the two generated
reassociation lemmas; 26–30 are reused endpoints. The successful
[09:41:12 audit log](../verification/focused-runs/ComplexFibreChartSectionsAudit-20261006T094112.log)
contains all 30 ordered type displays and all 30 named closures. Every closure
is exactly `propext`, `Classical.choice`, and `Quot.sound`. No warning or error
was emitted. The verifier requires source and output inventories to agree
exactly, remain ordered and unique, and use only subsets of those standard
axioms; any empty closure would remain empty. Printer output may contain `⋯`;
the pinned source definitions retain the full unabridged types and binders.

## 5. Exact compiler evidence and retained failures

The accepted tensor source SHA-256 is
`9734491d8fcb4629704c1a0c3c526de535972b561648dc6ce16e99606b640791`.
Its [09:36:10 receipt](../verification/focused-runs/ComplexFibreChartTensor-20261006T093610.json)
and [empty log](../verification/focused-runs/ComplexFibreChartTensor-20261006T093610.log)
record exit zero, unchanged source and recursive inputs, and five emitted
artifacts. The ordinary guard began at 09:36:09.977189 UTC, observed peak RSS
3,922,567,168 bytes, and drained at 09:36:30.040090 UTC. The timestamped receipt
therefore starts one second later than its guard filename; both exact
identities are preserved rather than inferred from a common filename.

The accepted sections source SHA-256 is
`d65f53046cd18299c051797146d50861af6c7f017932d2819e440c2134132eb1`.
Its [09:37:38 receipt](../verification/focused-runs/ComplexFibreChartSections-20261006T093738.json)
and [empty log](../verification/focused-runs/ComplexFibreChartSections-20261006T093738.log)
record a first-attempt success, unchanged source and inputs, and five emitted
artifacts. The ordinary guard observed peak RSS 3,908,718,592 bytes and drained
at 09:37:58.631941 UTC without a signal or error.

The first tensor attempt remains failed at source SHA-256
`4f3b71ee57c224e62b89083d9f2c4c10384039b3b94d07ef8e3c9823b12a92ab`.
Its [09:33:59 receipt](../verification/focused-runs/ComplexFibreChartTensor-20261006T093359.json)
and [failure log](../verification/focused-runs/ComplexFibreChartTensor-20261006T093359.log)
retain the unresolved right-projection simplification and both unused-simp
warnings. The guard observed peak RSS 3,897,507,840 bytes, stopped after the
concrete error, and drained at 09:34:19.103009 UTC. The repair spells the right
inclusion's underlying map as `RingHomClass.toRingHom includeRight` inside the
proof, matching Mathlib's projection lemma. It changes no public statement,
coordinate convention, scalar action, or hypothesis. The exact failed
source/input hashes and full bracket are retained; no separately saved failed
source-body snapshot is claimed.

The audit source SHA-256 is
`c888fe845e4438a5fb665c86f2028b35eefac780a5dcddd1b19f0c5334ab9ab7`.
Its [09:38:50 ordinary receipt](../verification/focused-runs/ComplexFibreChartSectionsAudit-20261006T093850.json)
and [empty failed log](../verification/focused-runs/ComplexFibreChartSectionsAudit-20261006T093850.log)
remain an RSS-stopped failure, with no type/closure output and no concrete
Lean error. Peak RSS was 4,913,213,440 bytes, above the ordinary
4,831,838,208-byte ceiling. The owned group drained at 09:39:00.861783 UTC.

A fresh prospective exact-source allowance was approved at 09:40:12 UTC for
one attempt of this 30-target audit under a 7,516,192,768-byte ceiling.
The [09:41:12 successful receipt](../verification/focused-runs/ComplexFibreChartSectionsAudit-20261006T094112.json)
records unchanged source/input tuples, exit zero, and two emitted artifacts.
Its compiler completed at 09:42:22.613344 UTC; its guard drained at
09:42:22.645063 UTC with peak RSS 6,492,729,344 bytes and no signal, concrete
error, or interruption. The distinct approval, consumed marker, wrapper,
guard, source, receipt, artifacts, log, and external bracket are pinned.
The wrapper SHA-256 is
`4d2b6060495fb21e09dbf201ac2073aca29bec806c093765609f552cd10527a9`.
The allowance is consumed and authorizes no retry or wider source cohort.

The ordinary profile remains one compiler, a 4,831,838,208-byte RSS ceiling,
8,589,934,592-byte admission threshold, 3,489,660,928-byte live reserve,
and 180-second time limit with unchanged locks. The fresh allowance changes
only the exact audit's RSS ceiling; admission, reserve, time, ownership checks,
and prohibition on concurrent compiler/packing helpers remain unchanged.
All previous one-use allowances remain consumed and were not reused.

## 6. Exact import qualification and immutable boundaries

The consumer-specific external manifest is
`.verification/complex-chart-basechange-external/ComplexFibreChartBaseChange.external-imports.json`,
SHA-256 `dfd4cfe52d5180cd7f587b1e91bb4cebd3b9863315972a3a1d87bb93839fc887`.
The read-only helper `verify_external_imports.py` in that directory has SHA-256
`1e96d2539c7d42d0a442f325181a6d3a68f2304d718f3ca38349992ae0c2b1d6`.
These private evidence paths are not public repository links.

The required frozen closure is exactly the already-qualified immutable-v2
union of 18 sources, three configuration inputs, and 198 artifacts/sidecars.
No new frozen tuple, artifact symlink, or binary copy was introduced.
The four direct frozen roots are `ProjectiveTwists.CoordinateRatios`,
`ProjectiveTwists.BasicSectionLocalization`, `Round4E.ProjectiveCurve`, and
`RelativeCanonical.PullbackLocalFrames` under `RequestProject`.

The local accepted predecessor closure contains exactly `AlgebraicFibres`,
`AffineSchemePoint`, `AffineComplexPoint`, `ProjectiveCoordinateGeneration`,
`ProjectiveSectionGeneration`, and `OriginalCurveSectionGeneration`.
The three new consumers have respectively 7/8/9 local source files,
6/7/8 accepted dependency receipts, and 30/35/40 local dependency artifacts.
Sections requires the actual accepted Tensor tuple; the audit requires both
actual accepted implementation tuples. Nine directly imported Lean/Mathlib
library modules have their first-root source/artifact paths and hashes checked.

The helper rechecks the original-curve, section, coordinate, and complete-v2
qualification chain at immutable hashes. Frozen imports retain their actual
successful S5B scope restored at S6. `PullbackLocalFrames` was an actual scoped
S5B Lake target; the other applicable baseline/dependency entries retain their
recorded classification. No fresh standalone S6 focused receipt is claimed.
First package-prefix source and artifact selection, literal paths, symlink
targets, full frozen source/artifact resolution maps, and historical restore
entries remain exact. No fallback source selection is asserted.

Every one of the five attempts has a distinct complete private pre/post
qualification bracket. All five nested qualification timestamps bracket the
exact guard; comparison recursively removes only fields named
`verified_at_utc`. For the failed tensor proof, the exact receipt reconstructs
the selected source hash, full consumer source map, each local source-resolution
hash, and the recomputed resolution digest. Every source path, dependency
receipt/artifact tuple, inherited qualification, and other private field
remains exact. No historical source-resolution information is erased.

Public completion output uses an explicit whitelist of source, import,
receipt, resolution, and qualification facts, together with the digest of each
full timestamp-normalized private qualification. Handoff projection contains
only published commit and handoff hash. Full private before/after comparisons
retain all non-time fields, including private provenance. Private Library
identifiers and raw prompts are excluded from the public result.

All eleven predecessor completion manifests remain immutable. The immediate
original-curve manifest, report, verifier, and handoff remain at SHA-256
`5cbaa284da2bcb3a21022b044835288692554041edde24fdf14cafe6792bbb0c`,
`47cabd83f87c3e6e4e6b9d67620be0cde771bb5698e0c1bd0cce27454b95e1bd`,
`3b856673beb95fcb472da6805e1beec606b7c18b3f0f8661fb4a4b30775f890b`, and
`f5878c181b27a21bbf8687b7f1db1b4dd75aaff5938861a6315292f13e8a9a39`.
The new verifier rechecks every predecessor's accepted sources, recursive
inputs, artifacts, and pinned evidence, together with the frozen preceding
section boundary and all consumed allowance records.

## 7. Fail-closed completion boundary

The new verifier is `.verification/verify_complex_chart_base_change.py`.
Default and `--check-only` modes are read-only. They invoke no compiler,
subprocess, guard, ledger mutation, preservation helper, archive, or
publication action. Missing, changed, nonterminal, or unfrozen exact evidence
fails closed. All accepted and failed receipts and guards must be reconciled,
each with its exact pinned consumer-specific bracket. Source and output
inventories are ordered and duplicate-free. No permission is inherited from
an earlier tranche's resource exception.

The exact source, audit, evidence, and report cohort is frozen only after
final compiler evidence and independent review. `--write-manifest` also
requires separately explicit authorization and exclusively creates the new
completion record; it cannot overwrite an existing manifest. This report
makes no preservation-allocation, archive, or publication claim.

## 8. Remaining construction

Bounded projective patches and analytic compactness of the actual complex
fibre remain unproved. This algebraic bridge adds no manifold theorem and
discharges no conditional smoothness or dimension hypothesis of an earlier
analytic checkpoint.

Global coefficient-line and metric gluing, literal global Dolbeault forms and
complementary currents, integration transpose, harmonic reduction, finite
integral-model comparison, geometric spectral cutoffs, regularization,
geometric analytic torsion, and Quillen comparison remain downstream.
Previously accepted finite Hermitian determinant transport retains its
finite-dimensional scope.
