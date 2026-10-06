# Topological properties of the actual complex rational points

2026-10-06 UTC. Branch `iteration-11-sparkie-internal-dolbeault-determinant`.
Published predecessor `4da16bfd11776335175a8536065047f1d8e49c00`, tree
`d25174133a49880d53ac8ef3def3f3006e213574`, after checked S6
`e1af08190c8834e0d0b8c28a7532f9c060ae628b`.

## Acceptance status: complete bounded seven-module checkpoint

**Five implementation modules and two plain audits passed, with 57 checked
declaration-type displays and 57 named standard-only axiom closures.**
All implementations and the 51-target generic audit passed the ordinary
resource profile. The six-target actual-fibre audit passed under a fresh
prospective exact-source one-use 7 GiB allowance, peaking at 6,525,820,928
bytes. It had no concrete error or interruption; its owned process group
drained at 07:20:59.252920 UTC. The allowance is consumed and authorizes no
retry.

The four source-elaboration failures and the ordinary actual-audit RSS stop
remain failed attempts with their original evidence. The final read-only
reconciliation checks the exact seven accepted source/input/artifact tuples,
all five failures, all six matching actual-fibre external runtime-v2 brackets,
the two separately ordered type and closure inventories, and all seven
frozen predecessor manifests and their accepted sources, recursive inputs,
artifacts, and evidence.

The proved endpoints use the unchanged actual `ComplexRationalPoint C σ`
carrier and exactly the previously accepted explicit topology
`complexRationalPointTopology C σ`. Second countability and Hausdorffness
have no new smoothness hypothesis. Local compactness uses precisely
`hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)` and the already
constructed `complexFibreChartedSpace C σ hSmooth`. Analytic compactness of
the whole fibre is not established by these results. No full-repository build
or CI result is claimed.

## 1. Second countability from an actual finite affine point cover

[`ComplexFibreCountability`](../RequestProject/Archimedean/ComplexFibreCountability.lean)
first proves second countability of each actual affine point space through
its accepted homeomorphism to the zero locus of a finite section-algebra
presentation in a finite product of standard complex spaces. The accepted
open embedding of that point space into the actual global point carrier
then supplies second countability of its image with the subspace topology.

The finite-cover proof installs algebraic properness of `complexFibreMap C σ`
and extracts a finite affine open cover of the underlying scheme. It then
uses the established characterization of membership in an affine point image
to cover every literal rational point. These images are open for the actual
analytic point topology, and the countable-open-cover theorem gives global
second countability. The `CompactSpace` instance used inside the extraction
is on the scheme's Zariski carrier. It is neither an input instance on the
analytic point carrier nor a proof of analytic compactness.

The exact global statements in the pinned source are:

    theorem complexRationalPoint_exists_finite_affine_open_cover :
      letI := complexRationalPointTopology C σ
      ∃ s : Set (complexFibre C σ).affineOpens, s.Finite ∧
        (∀ U ∈ s,
          IsOpen (Set.range
            (ComplexFibreAffinePoint.toComplexRationalPoint C σ U.val))) ∧
        (⋃ U ∈ s,
          Set.range (ComplexFibreAffinePoint.toComplexRationalPoint C σ U.val))
          = Set.univ

    theorem complexRationalPoint_secondCountableTopology :
      letI := complexRationalPointTopology C σ
      SecondCountableTopology (ComplexRationalPoint C σ)

Their ambient parameters are `{K : Type} [Field K] [NumberField K]`,
`C : ProjectiveFlatRelativeCurve K`, and `σ : K →+* ℂ`. They do not assume
`hSmooth`, Hausdorffness, or analytic compactness.

## 2. Local compactness from the accepted actual charted space

[`ComplexFibreLocalCompactness`](../RequestProject/Archimedean/ComplexFibreLocalCompactness.lean)
installs the same accepted point topology and charted-space structure.
The standard local compactness of the model `ℂ`, through the general
charted-space theorem, proves:

    theorem complexRationalPoint_locallyCompactSpace
      (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) :
      letI := complexRationalPointTopology C σ
      LocallyCompactSpace (ComplexRationalPoint C σ)

It uses no caller-supplied `T2Space`, `SecondCountableTopology`, or
`CompactSpace` instance on these points, and no analytic-transition
compatibility hypothesis. Local compactness is a local conclusion only.

## 3. Hausdorffness through the genuine scheme diagonal

The generic construction concerns `f : X ⟶ Spec (CommRingCat.of ℂ)`.
The accepted `GlobalSchemePoint f` topology is the evaluation-final topology
assembled from genuine affine scheme-point spaces.

[`AffinePointTensorTopology`](../RequestProject/Archimedean/AffinePointTensorTopology.lean)
constructs the actual complex-algebra homomorphism associated with a pair
of affine points on a tensor product. Continuity is proved by tensor
induction, reducing evaluations to sums and products of continuous complex
evaluations. The map to the underlying prime spectrum is continuous for
its Zariski topology because inverse images of principal basic opens are
nonvanishing evaluation loci. The two actual `Spec.map` projection
identities are retained, including their reassociated forms.

[`GlobalPointHausdorff`](../RequestProject/Archimedean/GlobalPointHausdorff.lean)
proves underlying-point injectivity over `ℂ`, first on affine opens and then
globally. The affine argument uses the actual complex section scalar
structures: equality of the underlying kernels forces agreement of every
evaluation after subtracting its value as a scalar.

The pair morphism is the genuine categorical pullback lift of the two
point morphisms. On each product of affine point spaces it factors through
the spectrum of the actual tensor product, so its map to the underlying
Zariski fibre-product carrier is jointly continuous. The disjoint union of
all actual affine point spaces maps continuously, openly, and surjectively
to `GlobalSchemePoint f`. The proof explicitly establishes this open
quotient map and its product; the product descent therefore does not rely
on an unjustified product rule for arbitrary final topologies.

Underlying-point injectivity identifies membership in the range of the
actual scheme diagonal with equality of the two literal complex points:

    pairUnderlying f p ∈ Set.range (pullback.diagonal f) ↔ p.1 = p.2

Consequently its inverse image is exactly
`Set.diagonal (GlobalSchemePoint f)`. Under `[IsSeparated f]`, the scheme
diagonal is a closed immersion and has Zariski-closed range. Pulling back
that range by the proved continuous pair map gives a closed analytic
equality diagonal and hence:

    theorem GlobalSchemePoint.t2Space_of_isSeparated [IsSeparated f] :
      T2Space (GlobalSchemePoint f)

The only added generic geometric hypothesis is algebraic separatedness.
Smoothness, finite type, analytic compactness, and Hausdorffness are not
additional inputs to this generic theorem.

[`ComplexFibreHausdorff`](../RequestProject/Archimedean/ComplexFibreHausdorff.lean)
specializes this route to the actual fibre. Its established algebraic
properness supplies separatedness, and the accepted
`complexRationalPointHomeomorphGlobal C σ` transports the result to exactly
the existing carrier and topology:

    theorem complexRationalPoint_t2Space :
      letI := complexRationalPointTopology C σ
      T2Space (ComplexRationalPoint C σ)

This actual endpoint asks the caller for neither separatedness nor analytic
compactness. The exact implementation tuples and both plain audits passed.

## 4. Exact type and axiom audits

The plain generic audit is
[`GlobalPointTopologyAudit`](../RequestProject/Archimedean/GlobalPointTopologyAudit.lean).
It has no `module` header and imports no actual-fibre or S6 specialization.
Its ordered `#check @...` list and ordered `#print axioms ...` list are
separately pinned by `.verification/verify_complex_point_topological_properties.py`.
The checked inventory includes all public tensor, underlying-point,
pair-map, affine-cover, product-open-quotient, and diagonal declarations,
including generated reassociation declarations.
Every one of its 51 named closures contains exactly `propext`,
`Classical.choice`, and `Quot.sound`.

The plain actual audit is
[`ComplexFibreTopologyAudit`](../RequestProject/Archimedean/ComplexFibreTopologyAudit.lean).
Its separate ordered type and closure lists each contain:

1. `ArithCoh.Archimedean.complexFibreAffinePoint_secondCountableTopology`
2. `ArithCoh.Archimedean.complexFibreAffinePoint_range_secondCountableTopology`
3. `ArithCoh.Archimedean.complexRationalPoint_exists_finite_affine_open_cover`
4. `ArithCoh.Archimedean.complexRationalPoint_secondCountableTopology`
5. `ArithCoh.Archimedean.complexRationalPoint_locallyCompactSpace`
6. `ArithCoh.Archimedean.complexRationalPoint_t2Space`

Every exact ordered type display and named closure occurs in the successful
audit logs. All 57 closures contain exactly `propext`, `Classical.choice`,
and `Quot.sound`. The verifier allows only subsets of these three axioms;
an empty closure, if applicable, must remain empty in the record. Compiler logs are checked pretty-printed
displays and can abbreviate terms. The pinned implementation sources
retain the exact unabridged statements, binders, hypotheses, and proofs.

## 5. Focused compiler evidence and retained failures

The accepted implementation and audit tuples are:

- Local compactness: source SHA-256
  `f2f4de23fc802737185d408ecc9f640e63fb469ae94e2ac1191886a86fc40b87`;
  [06:57:49 receipt](../verification/focused-runs/ComplexFibreLocalCompactness-20261006T065749.json)
  and [log](../verification/focused-runs/ComplexFibreLocalCompactness-20261006T065749.log);
  peak RSS 3,899,047,936 bytes.
- Second countability: source SHA-256
  `2b7fa443d40b5729e264d6d7fa6eb3bb87f6f2fcbd893dca91f118fadb9c5e72`;
  [07:01:39 receipt](../verification/focused-runs/ComplexFibreCountability-20261006T070139.json)
  and [log](../verification/focused-runs/ComplexFibreCountability-20261006T070139.log);
  peak RSS 3,903,504,384 bytes.
- Affine tensor topology: source SHA-256
  `6dd8379f97fc8b7cfada8747e6bde7efab2b43b3ad2699cf5c3abab65e4315a0`;
  [07:05:22 receipt](../verification/focused-runs/AffinePointTensorTopology-20261006T070522.json)
  and [log](../verification/focused-runs/AffinePointTensorTopology-20261006T070522.log);
  peak RSS 1,852,665,856 bytes.
- Generic Hausdorffness: source SHA-256
  `7dc03b5dd3d2d36606a873a7a3f6caabc496a01290ab3e121a6b10e47c0fa555`;
  [07:12:56 receipt](../verification/focused-runs/GlobalPointHausdorff-20261006T071256.json)
  and [log](../verification/focused-runs/GlobalPointHausdorff-20261006T071256.log);
  peak RSS 2,071,351,296 bytes.
- Actual Hausdorffness: source SHA-256
  `23df1466f33bc85304ff2d2d449be3946428e0aab6361e7e136d5b7e452bdd2d`;
  [07:13:51 receipt](../verification/focused-runs/ComplexFibreHausdorff-20261006T071351.json)
  and [log](../verification/focused-runs/ComplexFibreHausdorff-20261006T071351.log);
  peak RSS 3,895,119,872 bytes.
- Generic plain audit: source SHA-256
  `a80fb63ce1f770f9400afe7cbe342255fbdd3cbebed0a54ddbb435bb0fd253de`;
  [07:14:51 receipt](../verification/focused-runs/GlobalPointTopologyAudit-20261006T071451.json)
  and [type and closure log](../verification/focused-runs/GlobalPointTopologyAudit-20261006T071451.log);
  peak RSS 3,417,964,544 bytes.
- Actual-fibre plain audit: source SHA-256
  `d2bf33f2b005a98ff7ff9b04fa47db825d8b2a70491a40fa1145a56e4618a429`;
  [07:20:29 receipt](../verification/focused-runs/ComplexFibreTopologyAudit-20261006T072029.json)
  and [type and closure log](../verification/focused-runs/ComplexFibreTopologyAudit-20261006T072029.log);
  peak RSS 6,525,820,928 bytes under its exact-source one-use allowance.

Each accepted tuple pins source, recursive local inputs, emitted artifacts,
canonical and timestamped receipts, log, and exact resource guard. The owned
process groups drained. Every actual-fibre attempt has matching external
runtime-v2 qualifications before and after its exact guard. Generic modules
have no external-S6 qualification requirement because their import closures
do not contain those roots.

The 06:58:56 countability attempt failed with a concrete function-application
elaboration error. The 07:02:18 affine tensor attempt failed with an unsolved
principal-basic-open goal and retained its unused-simp warnings. The
07:06:19 generic Hausdorff attempt failed with concrete elaboration errors,
beginning with the subtraction/equality conversion at line 62. Its later
possibly-looping-simp warning is preserved in the failed log and does not
constitute an accepted declaration. The 07:09:42 generic Hausdorff attempt
failed at the deterministic 200,000-heartbeat limit in the sigma-product
continuity argument; this is an elaboration failure, not an RSS stop. A small
private sigma-product continuity lemma repaired the proof without increasing
heartbeat or resource limits or changing the public declaration inventory.
All four source-elaboration failures' original guards, receipts, logs, exact source/input tuples, errors,
and warnings are retained. Their owned groups drained. Later successful
repairs do not reclassify these attempts as accepted.

The ordinary actual-fibre audit at 07:17:42 UTC stopped during import loading
at an observed peak RSS of 4,900,364,288 bytes, above the ordinary
4,831,838,208-byte ceiling. It reported no concrete Lean error and produced
an empty log, so it checked no displayed declaration types or named axiom
closures. Its owned process group drained at 07:17:52.268190 UTC. Its
original failed receipt, guard, empty log, and matching external runtime-v2
bracket are retained as the fifth failed attempt. A fresh prospective
exact-source allowance was granted at 07:19:14 UTC for one six-target audit
attempt with a 7,516,192,768-byte RSS ceiling. That distinct 07:20:29 attempt
passed without changing the audit source. Its success does not alter the
ordinary failure or permit another run.

## 6. Fail-closed reconciliation and preservation boundary

The new verifier is `.verification/verify_complex_point_topological_properties.py`.
Its default and `--check-only` modes are read-only. It invokes no compiler,
guard, subprocess, preservation helper, ledger mutation, or publication
action. Missing or changed source/input/artifact/receipt/log/guard tuples,
unreconciled attempts, mismatched type or closure output, and incomplete
actual-fibre external brackets fail closed. The exact cohort is frozen
only after final evidence and semantic review. `--write-manifest` exclusively
creates the new completion manifest after every check passes; it cannot
overwrite an existing manifest. Read-only reconciliation also compares an
existing new manifest against the checked result, allowing only current
verification timestamps to vary.

All seven predecessor manifests remain frozen, including the latest
`verification/GLOBAL_COMPLEX_ANALYTIC_MANIFOLD_2026-10-06.json`, SHA-256
`4573536175e385de51d20ccd50e595a08b1e8921d4e7b37747727aa9b1378882`.
The verifier rechecks their accepted sources, recursive inputs, artifacts,
receipts, logs, guards, and embedded path/hash evidence unchanged. The older
finite determinant, literal chart, affine complex point, smooth local chart,
principal-open transition, and global point-cover records retain their own
precise scopes and qualification histories.

The ordinary profile remains one compiler, 4,831,838,208-byte RSS ceiling,
8,589,934,592-byte admission threshold, 3,489,660,928-byte live reserve,
and 180-second limit with all locks. Every predecessor exception is consumed
and authorizes no additional attempt. The fresh 07:19:14 UTC allowance
covers only one six-target `ComplexFibreTopologyAudit` attempt at source
SHA-256 `d2bf33f2b005a98ff7ff9b04fa47db825d8b2a70491a40fa1145a56e4618a429`.
Its restricted 7 GiB wrapper must retain the ordinary admission threshold,
live reserve, 180-second limit, and compiler locks. It authorizes no retry
or other compiler or packing helper. Its exact approval, consumed one-use
marker, restricted wrapper, guard, terminal receipt, artifacts, and external
bracket are checked and pinned. The ordinary wrapper is unchanged.

At the published predecessor handoff, the existing 36 MiB preservation
allocation had 37,523,456 bytes recorded against its 37,748,736-byte total,
leaving 225,280 bytes. This report makes no new checkpoint allocation,
archive, or publication claim. Additional prospective reservation and any
later bounded checkpoint preservation or publication have separate evidence.

## 7. Remaining analytic construction

This tranche addresses separation, countability, and local compactness on
the actual analytic point carrier. Analytic compactness, coefficient-line
and metric gluing, literal global Dolbeault forms and complementary currents,
the differential and integration transpose, harmonic reduction and integral
comparison, geometric spectral cutoffs, regularization, geometric analytic
torsion, and Quillen comparison remain downstream. The already checked finite
Hermitian determinant transport is a separate finite-dimensional result.
