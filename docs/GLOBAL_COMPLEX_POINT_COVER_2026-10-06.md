# Global complex points, affine open embeddings, and a constructed chart cover

2026-10-06 UTC. Branch `iteration-11-sparkie-internal-dolbeault-determinant`.
Published predecessor `f74dcc2deba1b18901b06f2ad9887d235c91cdaf`, tree
`82146494f930d34a57037ead54f1d3bf401794f3`, after checked S6
`e1af08190c8834e0d0b8c28a7532f9c060ae628b`. Main is outside this checkpoint.

## Acceptance status: complete bounded ten-module checkpoint

**All ten focused modules are accepted: six implementations and four audits,
with 43 standard-only named axiom closures (9 + 1 + 8 + 25) and 45 checked
declaration types (9 + 1 + 8 + 27).** Nine modules passed the ordinary resource
profile. The consolidated 25-target `ComplexFibreChartedSpaceAudit` passed
under a fresh, prospective, exact-source one-use 7 GiB allowance. Its peak RSS
was 6,521,663,488 bytes, below the 7,516,192,768-byte ceiling; it had no
interruption or concrete error, and its owned process group drained at
06:21:02.692548 UTC. The allowance is now consumed and permits no further attempt.

The prior ordinary audit attempt stopped during import loading at an observed
4,912,091,136-byte RSS, before any type or closure output, with an empty log
and clean owned-process drain. It remains a failed attempt together with the
two earlier source-elaboration failures. No failed attempt is reclassified.
All predecessor allowances remain consumed and unchanged.

Full read-only reconciliation checks all ten exact source, recursive local
input, artifact, canonical and timestamped receipt, log, guard, and drain
tuples; the exact ordered 45 type displays and 43 standard-only closures;
current frozen external runtime-v2 qualification and matching pre/post
brackets; and all five frozen predecessor manifests and their source/artifact
tuples. The new completion manifest records this exact bounded cohort.

The new fail-closed verifier is `.verification/verify_global_point_cover.py`.
Its default operation and `--check-only` are read-only. `--write-manifest`
can create a new manifest only after all exact checks pass and never overwrites
one. The exact final report itself is part of the pinned tuple.

The bounded mathematical endpoint is a constructed `ChartedSpace ℂ` on the
unchanged actual `ComplexRationalPoint` carrier, with a topology assembled from
all genuine affine point spaces and an atlas equal to the range of one fixed,
proved regular chart per point. Full-overlap analytic compatibility and
`IsManifold` remain downstream. This is progress toward literal global forms
and currents; it is not their construction, harmonic reduction, spectral
regularization, analytic torsion, or a Quillen comparison.

## 1. Genuine global points, actual affine ranges, and coverage

[`GlobalSchemePoint`](../RequestProject/Archimedean/GlobalSchemePoint.lean)
uses an actual scheme `X` and morphism
`f : X ⟶ Spec (CommRingCat.of ℂ)`. Its rigid wrapper contains precisely

    point : {p : Spec (CommRingCat.of ℂ) ⟶ X //
      p ≫ f = 𝟙 (Spec (CommRingCat.of ℂ))}.

`GlobalSchemePoint.equivRawPoint` is an equivalence to that exact subtype.
The wrapper keeps the global carrier distinct from the affine
section-evaluation carrier, including on a nonaffine open, so a generic
raw-subtype topology instance cannot produce a diamond. No global-section-only
point replacement or topology is used.

For any open `U`, `AffineSchemePoint.toGlobalPoint f U p` has actual morphism
`p.1 ≫ U.ι`. Monomorphism of the open immersion proves injectivity. The
restriction identity `toGlobalPoint_mapOfLE` preserves the actual global
point. The range is exactly

    p ∈ Set.range (toGlobalPoint f U) ↔ p.point.val default ∈ U.

This geometric factorization does not assume `U` affine. Every genuine global
point has a lift to some actual affine open, as proved by
`GlobalSchemePoint.exists_affinePoint`. Coverage is a theorem about the actual
scheme-valued points, not a supplied atlas property.

## 2. Common principal points establish arbitrary analytic-open images

[`CommonPrincipalPoint`](../RequestProject/Archimedean/CommonPrincipalPoint.lean)
proves `AffineSchemePoint.exists_commonPrincipal_pointLift`. For affine opens
`U`, `V`, points `pU`, `pV`, and the actual equality

    pU.1 ≫ U.ι = pV.1 ≫ V.ι,

there exist an open `W`, inclusions `iU : W ≤ U`, `iV : W ≤ V`, actual sections
`a : Γ(X,U)`, `b : Γ(X,V)`, and a genuine `q : AffineSchemePoint f W` such that

    W = X.basicOpen a ∧ W = X.basicOpen b
    mapOfLE f iU q = pU ∧ mapOfLE f iV q = pV.

This construction needs no chart, analytic-evaluation assumption, smoothness,
or global topology. It does not put the section-evaluation topology of an
arbitrary nonaffine intersection in place of the required global topology.

## 3. The final topology and its exact universal criteria

[`GlobalPointAffineTopology`](../RequestProject/Archimedean/GlobalPointAffineTopology.lean)
installs the topology on the rigid wrapper by the literal definition

    ⨆ U : X.affineOpens,
      TopologicalSpace.coinduced (AffineSchemePoint.toGlobalPoint f U.val) inferInstance.

`GlobalSchemePoint.isOpen_iff` proves, for every `S : Set (GlobalSchemePoint f)`,

    IsOpen S ↔ ∀ U : X.affineOpens,
      IsOpen (AffineSchemePoint.toGlobalPoint f U.val ⁻¹' S).

`GlobalSchemePoint.continuous_iff` proves, for any topological target `T` and
`g : GlobalSchemePoint f → T`,

    Continuous g ↔ ∀ U : X.affineOpens,
      Continuous (g ∘ AffineSchemePoint.toGlobalPoint f U.val).

These statements have no smoothness, finite-type, separation, or properness
hypothesis. Each affine inclusion is continuous. The common-principal point
lift and the frozen principal-open embedding theorem show that for affine
`U`, `V` and *any* analytic-open `S : Set (AffineSchemePoint f U)`,

    IsOpen (toGlobalPoint f V ⁻¹' (toGlobalPoint f U '' S)).

The proof supplies a neighborhood of each lifted common point through its
actual common principal refinement. Consequently `isOpenMap_toGlobalPoint`
and `isOpenEmbedding_toGlobalPoint` prove that each true affine inclusion is
an open embedding for its established complex-evaluation topology. This
includes open images of arbitrary analytic-open subsets, not merely images
of Zariski opens. `isOpen_range_toGlobalPoint` is a corollary.

## 4. Explicit transport to the unchanged actual fibre point carrier

[`ComplexFibrePointTopology`](../RequestProject/Archimedean/ComplexFibrePointTopology.lean)
works with `{K : Type} [Field K] [NumberField K]`, the existing
`C : ProjectiveFlatRelativeCurve K`, and `σ : K →+* ℂ`.
`complexRationalPointEquivGlobal` identifies the existing point subtype with
`GlobalSchemePoint (complexFibreMap C σ)` without changing that subtype.
`complexRationalPointTopology` is an explicit induced topology value;
`complexRationalPointHomeomorphGlobal` is the actual homeomorphism.
All topology-dependent statements install this value explicitly with
`letI := complexRationalPointTopology C σ`. No generic raw-subtype topology
instance is introduced.

The homeomorphism intertwines the already-existing literal inclusion
`ComplexFibreAffinePoint.toComplexRationalPoint` with `toGlobalPoint`.
`mem_range_toComplexRationalPoint_iff` identifies its exact geometric range;
`isOpenEmbedding_toComplexRationalPoint`, its continuity and open-map
corollaries, `complexRationalPoint_exists_affine`, and
`complexRationalPoint_isOpen_iff` transport the proved global properties.
This topology construction requires no smoothness hypothesis.

## 5. A proved witness chosen once per point

[`ComplexFibreChosenChart`](../RequestProject/Archimedean/ComplexFibreChosenChart.lean)
retains the affine open, affineness proof, genuine affine center, actual local
chart, actual regular section, anchor, source membership, center value,
regular-coordinate identity, and analytic inverse section evaluations of the
already-proved single-point regular-chart construction.

`ComplexFibreRegularChartData` packages these proved data.
`complexFibreRegularChartData_nonempty` obtains every field from the frozen
`complexFibre_exists_affineRegularChart` theorem under precisely

    hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C).

`complexFibreChosenChart C σ hSmooth p` chooses one such witness for each
point once. No manifold, atlas, global analytic-compatibility theorem, or
conclusion-shaped analytic hypothesis is supplied as input. In particular,
putting properties in this record does not assume their existence: the
nonemptiness theorem discharges all of them using the actual construction.
The record's `analytic_inverse_evaluation` field is type-checked separately
alongside the record declaration; neither of those two extra type displays is
counted as an additional named axiom closure.

## 6. Literal lifted charts and the exact chosen-range atlas

[`ComplexFibreChartedSpace`](../RequestProject/Archimedean/ComplexFibreChartedSpace.lean)
lifts each fixed chosen regular chart through the proved open embedding of
its actual affine-point inclusion. Let `d := complexFibreChosenChart C σ hSmooth p`
and `ι := ComplexFibreAffinePoint.toComplexRationalPoint C σ d.affineOpen`.
The construction proves these literal identities:

    (complexFibreGlobalChartAt C σ hSmooth p).source = ι '' d.chart.source
    (complexFibreGlobalChartAt C σ hSmooth p).target = d.chart.target
    (complexFibreGlobalChartAt C σ hSmooth p).symm = ι ∘ d.chart.symm
    complexFibreGlobalChartAt C σ hSmooth p (ι q) = d.chart q.

The regular-coordinate identity is the same actual section evaluation minus
its chosen center evaluation. The anchor and original source membership prove
that `p` belongs to this lifted chart source, and its chart value is zero.
The sources cover every actual complex rational point:

    (⋃ p : ComplexRationalPoint C σ,
      (complexFibreGlobalChartAt C σ hSmooth p).source) = Set.univ.

`complexFibreChartedSpace` constructs `ChartedSpace ℂ (ComplexRationalPoint C σ)`
with the explicit transported topology. Its atlas and selected chart are exactly

    atlas = Set.range (complexFibreGlobalChartAt C σ hSmooth)
    chartAt p = complexFibreGlobalChartAt C σ hSmooth p.

The same `hSmooth` is the only additional hypothesis at this stage. The
constructed chart cover is not yet a proof that the global transition maps
are analytic on their full overlap domains.

## 7. Exact declaration inventory and the meaning of the logs

The following inventories are exact ordered audit targets. Every listed
closure must use only `Classical.choice`, `propext`, and `Quot.sound` (or a
subset, including none). Each checked type is paired with its pinned source,
accepted timestamped log and receipt, and canonical receipt in the evidence
inventory below. Logs are **checked pretty-printed declaration types**; Lean
may print `⋯`. They are not described as fully expanded or unabridged types.
Exact unabridged statements, binders, hypotheses, definitions, and proofs are
in the pinned implementation sources.

### GlobalSchemePointAudit

- `ArithCoh.Archimedean.GlobalSchemePoint`
- `ArithCoh.Archimedean.GlobalSchemePoint.ext`
- `ArithCoh.Archimedean.GlobalSchemePoint.equivRawPoint`
- `ArithCoh.Archimedean.AffineSchemePoint.toGlobalPoint`
- `ArithCoh.Archimedean.AffineSchemePoint.toGlobalPoint_point`
- `ArithCoh.Archimedean.AffineSchemePoint.toGlobalPoint_injective`
- `ArithCoh.Archimedean.AffineSchemePoint.toGlobalPoint_mapOfLE`
- `ArithCoh.Archimedean.AffineSchemePoint.mem_range_toGlobalPoint_iff`
- `ArithCoh.Archimedean.GlobalSchemePoint.exists_affinePoint`

### CommonPrincipalPointAudit

- `ArithCoh.Archimedean.AffineSchemePoint.exists_commonPrincipal_pointLift`

### GlobalPointAffineTopologyAudit

- `ArithCoh.Archimedean.GlobalSchemePoint.instTopologicalSpace`
- `ArithCoh.Archimedean.GlobalSchemePoint.isOpen_iff`
- `ArithCoh.Archimedean.GlobalSchemePoint.continuous_iff`
- `ArithCoh.Archimedean.AffineSchemePoint.continuous_toGlobalPoint`
- `ArithCoh.Archimedean.AffineSchemePoint.isOpen_preimage_image_toGlobalPoint`
- `ArithCoh.Archimedean.AffineSchemePoint.isOpenMap_toGlobalPoint`
- `ArithCoh.Archimedean.AffineSchemePoint.isOpenEmbedding_toGlobalPoint`
- `ArithCoh.Archimedean.AffineSchemePoint.isOpen_range_toGlobalPoint`

### ComplexFibreChartedSpaceAudit

- `ArithCoh.Archimedean.complexRationalPointEquivGlobal`
- `ArithCoh.Archimedean.complexRationalPointTopology`
- `ArithCoh.Archimedean.complexRationalPointHomeomorphGlobal`
- `ArithCoh.Archimedean.complexRationalPointHomeomorphGlobal_apply_point`
- `ArithCoh.Archimedean.ComplexFibreAffinePoint.homeomorphGlobal_toComplexRationalPoint`
- `ArithCoh.Archimedean.ComplexFibreAffinePoint.mem_range_toComplexRationalPoint_iff`
- `ArithCoh.Archimedean.ComplexFibreAffinePoint.isOpenEmbedding_toComplexRationalPoint`
- `ArithCoh.Archimedean.ComplexFibreAffinePoint.continuous_toComplexRationalPoint`
- `ArithCoh.Archimedean.ComplexFibreAffinePoint.isOpenMap_toComplexRationalPoint`
- `ArithCoh.Archimedean.complexRationalPoint_exists_affine`
- `ArithCoh.Archimedean.complexRationalPoint_isOpen_iff`
- `ArithCoh.Archimedean.ComplexFibreRegularChartData` (type display only; no separate named closure)
- `ArithCoh.Archimedean.ComplexFibreRegularChartData.analytic_inverse_evaluation` (type display only; no separate named closure)
- `ArithCoh.Archimedean.complexFibreRegularChartData_nonempty`
- `ArithCoh.Archimedean.complexFibreChosenChart`
- `ArithCoh.Archimedean.complexFibreGlobalChartAt`
- `ArithCoh.Archimedean.complexFibreGlobalChartAt_source`
- `ArithCoh.Archimedean.complexFibreGlobalChartAt_target`
- `ArithCoh.Archimedean.complexFibreGlobalChartAt_symm`
- `ArithCoh.Archimedean.complexFibreGlobalChartAt_apply`
- `ArithCoh.Archimedean.complexFibreGlobalChartAt_regularCoordinate`
- `ArithCoh.Archimedean.complexFibreGlobalChartAt_mem_source`
- `ArithCoh.Archimedean.complexFibreGlobalChartAt_center`
- `ArithCoh.Archimedean.complexFibreGlobalChartAt_sources_cover`
- `ArithCoh.Archimedean.complexFibreChartedSpace`
- `ArithCoh.Archimedean.complexFibreChartedSpace_atlas`
- `ArithCoh.Archimedean.complexFibreChartedSpace_chartAt`

## 8. Focused compiler evidence

Each accepted module below has its exact source SHA-256, recursive local
source/configuration closure, `.olean`/`.ilean` and appropriate implementation
artifacts, canonical and timestamped receipts, log, ordinary or exact-source one-use resource guard,
and drained owned process group pinned by the verifier. A successful import
alone does not substitute for a named closure. The standalone
`ComplexFibrePointTopologyAudit` was never compiled and was removed after its
declarations were incorporated in the consolidated audit. It is excluded.
No full-repository build is claimed.

| Module | Source SHA-256 | Focused evidence |
| --- | --- | --- |
| [GlobalSchemePoint](../RequestProject/Archimedean/GlobalSchemePoint.lean) | `d602d9ba7ae7dc6af0aa2ab8b8b319f7058ce54c6d1afa6eda6885a429ef2a93` | [run receipt](../verification/focused-runs/GlobalSchemePoint-20261006T055801.json) · [canonical receipt](../verification/focused-runs/receipts/RequestProject.Archimedean.GlobalSchemePoint.json) · [log](../verification/focused-runs/GlobalSchemePoint-20261006T055801.log) |
| [CommonPrincipalPoint](../RequestProject/Archimedean/CommonPrincipalPoint.lean) | `1dca17779abd3964064c04fba3f7ab2516b7ff4f724be2493bd661e7f8dcc83f` | [run receipt](../verification/focused-runs/CommonPrincipalPoint-20261006T055840.json) · [canonical receipt](../verification/focused-runs/receipts/RequestProject.Archimedean.CommonPrincipalPoint.json) · [log](../verification/focused-runs/CommonPrincipalPoint-20261006T055840.log) |
| [GlobalPointAffineTopology](../RequestProject/Archimedean/GlobalPointAffineTopology.lean) | `a6395d5a5ce901ba609b6a72054ebb45f7a4b2f53d5b1a7d167e501798ffc8d4` | [run receipt](../verification/focused-runs/GlobalPointAffineTopology-20261006T060037.json) · [canonical receipt](../verification/focused-runs/receipts/RequestProject.Archimedean.GlobalPointAffineTopology.json) · [log](../verification/focused-runs/GlobalPointAffineTopology-20261006T060037.log) |
| [ComplexFibrePointTopology](../RequestProject/Archimedean/ComplexFibrePointTopology.lean) | `00e7e37db2e8be993b1c7b0810e594f33ecfd88fbf1225e832732774628432f3` | [run receipt](../verification/focused-runs/ComplexFibrePointTopology-20261006T060452.json) · [canonical receipt](../verification/focused-runs/receipts/RequestProject.Archimedean.ComplexFibrePointTopology.json) · [log](../verification/focused-runs/ComplexFibrePointTopology-20261006T060452.log) |
| [ComplexFibreChosenChart](../RequestProject/Archimedean/ComplexFibreChosenChart.lean) | `480bc64a27d952df077c9fe41c2225572f89bbde3291741043aa2b1803a69e0b` | [run receipt](../verification/focused-runs/ComplexFibreChosenChart-20261006T060636.json) · [canonical receipt](../verification/focused-runs/receipts/RequestProject.Archimedean.ComplexFibreChosenChart.json) · [log](../verification/focused-runs/ComplexFibreChosenChart-20261006T060636.log) |
| [ComplexFibreChartedSpace](../RequestProject/Archimedean/ComplexFibreChartedSpace.lean) | `319db8714d998a2d5a597d985afcf42d21e536f33d433aaf96ccb6cc9b4970bc` | [run receipt](../verification/focused-runs/ComplexFibreChartedSpace-20261006T061406.json) · [canonical receipt](../verification/focused-runs/receipts/RequestProject.Archimedean.ComplexFibreChartedSpace.json) · [log](../verification/focused-runs/ComplexFibreChartedSpace-20261006T061406.log) |
| [GlobalSchemePointAudit](../RequestProject/Archimedean/GlobalSchemePointAudit.lean) | `554747437bd866a097431bee9e6b657e715874ff518399cef410b0445038cc08` | [run receipt](../verification/focused-runs/GlobalSchemePointAudit-20261006T060946.json) · [canonical receipt](../verification/focused-runs/receipts/RequestProject.Archimedean.GlobalSchemePointAudit.json) · [log](../verification/focused-runs/GlobalSchemePointAudit-20261006T060946.log) |
| [CommonPrincipalPointAudit](../RequestProject/Archimedean/CommonPrincipalPointAudit.lean) | `884adf2cd819da03795fc83e09d220b28b4a66460ef11a371b29fb2202843a9e` | [run receipt](../verification/focused-runs/CommonPrincipalPointAudit-20261006T061145.json) · [canonical receipt](../verification/focused-runs/receipts/RequestProject.Archimedean.CommonPrincipalPointAudit.json) · [log](../verification/focused-runs/CommonPrincipalPointAudit-20261006T061145.log) |
| [GlobalPointAffineTopologyAudit](../RequestProject/Archimedean/GlobalPointAffineTopologyAudit.lean) | `375a9e87889a65a81d1e70316a5e512ce9027bc873d96ede001238611705699a` | [run receipt](../verification/focused-runs/GlobalPointAffineTopologyAudit-20261006T061754.json) · [canonical receipt](../verification/focused-runs/receipts/RequestProject.Archimedean.GlobalPointAffineTopologyAudit.json) · [log](../verification/focused-runs/GlobalPointAffineTopologyAudit-20261006T061754.log) |
| [ComplexFibreChartedSpaceAudit](../RequestProject/Archimedean/ComplexFibreChartedSpaceAudit.lean) | `074fe50f3a4738ea715cbfd1fd47135ed3d1f8109fd7d0d8e5c82a10af20679d` | [run receipt](../verification/focused-runs/ComplexFibreChartedSpaceAudit-20261006T061952.json) · [canonical receipt](../verification/focused-runs/receipts/RequestProject.Archimedean.ComplexFibreChartedSpaceAudit.json) · [log](../verification/focused-runs/ComplexFibreChartedSpaceAudit-20261006T061952.log) |

The ordinary resource profile is one compiler, a 4,831,838,208-byte RSS ceiling,
8,589,934,592-byte admission threshold, 3,489,660,928-byte live reserve, and
180-second limit. The final consolidated audit alone used its fresh
7,516,192,768-byte RSS ceiling, while retaining the same admission, reserve,
time limit, and one-compiler conditions. The ordinary wrapper, canonical
guard, and cached compiler environment remain hash-pinned. The new allowance
was approved before its single attempt and marker consumption, and its exact
source, 25 targets, one-use wrapper, approval and consumed marker are pinned.
All predecessor one-use allowances are consumed and unchanged; none authorizes
this cohort. No archive, upload,
publication, or additional preservation allocation is made by this report.

The consumed one-use wrapper and its emitted guard retain a stale descriptive
`purpose` label naming the predecessor `ComplexFibreChartCompatibilityAudit`
and timestamp `2026-10-06T05:28:55Z`. That label is not used as authorization.
The operative one-source restriction, actual source field and SHA-256, fresh
prospective approval, and consumed marker all identify this checkpoint's
25-target `ComplexFibreChartedSpaceAudit`. The verifier checks those operative
records explicitly. The original wrapper and guard bytes are preserved;
this provenance caveat is also recorded in the new manifest.

## 9. Preserved unsuccessful attempts

All three failed attempts remain failed, with original timestamped
receipts and logs and their drained guard evidence. The first
`GlobalSchemePointAudit` source used a `module` header, under which Lean
rejected `#print axioms`; the corrected plain audit subsequently passed its
nine-target closure check. The first `ComplexFibreChartedSpace` source omitted
the explicit open-embedding argument to `lift_openEmbedding_apply`; its
repaired exact source subsequently compiled. Failed-source hashes remain in
the failed receipts and are not replaced by the accepted-source hashes. The
consolidated audit's ordinary attempt stopped solely at its RSS guard while
loading imports: the log was empty, no concrete source-elaboration error was
reported, and no type or closure output was accepted.

- `ComplexFibreChartedSpace` at `2026-10-06T06:07:40.961353+00:00`: source `623497f1e581a28ddeaa0184096c3f8a6aa0a552e18ad3db2ceac83cf200f687`, exit 1. Original receipt: `verification/focused-runs/ComplexFibreChartedSpace-20261006T060740.json`; original log: `verification/focused-runs/ComplexFibreChartedSpace-20261006T060740.log`. Guard: `.verification/guarded-hermitian-20261006T060740.json`.
- `GlobalSchemePointAudit` at `2026-10-06T06:02:10.895469+00:00`: source `5ccc02419904cf50bcd058ed8c4537f6c94265b21596d187d082e7444748557a`, exit 1. Original receipt: `verification/focused-runs/GlobalSchemePointAudit-20261006T060210.json`; original log: `verification/focused-runs/GlobalSchemePointAudit-20261006T060210.log`. Guard: `.verification/guarded-hermitian-20261006T060210.json`.

- `ComplexFibreChartedSpaceAudit` at `2026-10-06T06:18:21.415926+00:00`: source `074fe50f3a4738ea715cbfd1fd47135ed3d1f8109fd7d0d8e5c82a10af20679d`, exit -2. Original receipt: `verification/focused-runs/ComplexFibreChartedSpaceAudit-20261006T061821.json`; original log: `verification/focused-runs/ComplexFibreChartedSpaceAudit-20261006T061821.log`. Guard: `.verification/guarded-hermitian-20261006T061821.json`.

## 10. External S6 provenance and frozen predecessors

The actual-fibre modules import the same qualified external S6 roots. The
external runtime-v2 manifest is
`.verification/archimedean-external/AlgebraicFibres.external-imports.v2.json`,
SHA-256 `9f113069e6ea796ad028a240a95b95038986aae99a7731c7ec4c838db0129981`.
The read-only v2 verifier is pinned at
`46b0404cb2478922744b48041eeb3a071f415c6d87a94b51a4417741fdbdced3`.
Current qualification must match every field of the frozen runtime tuple,
except capture time, including package-prefix import resolutions.

Every actual `ComplexFibrePointTopology`, `ComplexFibreChosenChart`,
`ComplexFibreChartedSpace`, and `ComplexFibreChartedSpaceAudit` compiler guard
must have exact, matching pre/post v2 captures bracketing the guard. The failed
06:07 ChartedSpace guard and failed 06:18 consolidated audit guard also retain
their own brackets. Missing or stale
brackets are a hard failure. No mutable external runtime tree is promoted to
an unqualified assumption.

Five predecessor completion manifests remain byte-for-byte frozen; all their
accepted source and artifact hashes must still match:

- `verification/PRINCIPAL_OPEN_TRANSITIONS_2026-10-06.json`: SHA-256 `921fc4773f4b6077a3e5b8c00ccfc2f2726c4155fc74f41c1695f7e878b5c182`, 18 accepted modules.
- `verification/SMOOTH_AFFINE_LOCAL_CHARTS_2026-10-06.json`: SHA-256 `518795d168bc3606f7e7f086822ec460c94c15332ef6c6afa9290ab1b71425ed`, 12 accepted modules.
- `verification/AFFINE_COMPLEX_POINTS_2026-10-06.json`: SHA-256 `84ec56956a56c0d69d21cab171e8db1e2f382b72c134a254f1aa8f821b1d1486`, 8 accepted modules.
- `verification/ARCHIMEDEAN_LITERAL_CHART_2026-10-06.json`: SHA-256 `0299f45aef050e2f6aaf2f68aafe8fd666edd8da7ce3c38d7719f6494f5d5e5d`, 13 accepted modules.
- `verification/FINITE_HERMITIAN_COMPLETE_2026-10-06.json`: SHA-256 `98f4b4e598826bdeddf8766026183e8f1be29968edaa88947f725d1ec97e3f28`, 19 accepted modules.

## 11. Exact remaining boundary

The next adapter must use the fixed chosen charts above, compare their actual
full-overlap points through common principal refinements, and identify the
local transition germs with the full global transition map. Existing local
principal-refinement analyticity does not by itself establish that adapter.
No `IsManifold`, Hausdorffness, second countability, or analytic compactness
result is asserted. Coefficient-line and metric gluing, literal Dolbeault
forms and complementary currents, the continuous pairing and integration
transpose identity remain unconstructed here.

Harmonic reduction, actual finite-model/integration comparison, geometric
spectral subcomplexes, regularization, geometric analytic torsion, and Quillen
comparison remain downstream. The finite Hermitian determinant transport
predecessor stays separate. Neither harmonic theta values nor the arithmetic
mapping-fibre architecture are redefined by this bounded checkpoint.
