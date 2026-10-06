# Actual projective chart sections over geometric base scalars

2026-10-06 UTC. Branch `iteration-11-sparkie-internal-dolbeault-determinant`.
Published predecessor `7be19f235d31c82806d94210703420cccc43c3e2`, after checked
S6 `e1af08190c8834e0d0b8c28a7532f9c060ae628b`.

## Acceptance status: complete bounded two-module checkpoint

**One implementation and one plain audit passed, with 15 checked type
displays and 15 named standard-only axiom closures.** The implementation
passed its ordinary run started at 08:29:25 UTC and completed at
08:29:45.640334 UTC. The audit passed under a fresh prospective exact-source
one-use 7 GiB allowance, peaking at 6,462,619,648 bytes. Its owned process
group drained at 08:37:17.693873 UTC with no concrete error or interruption.
The successful source and recursive local input tuples were unchanged.
Both successful logs contain no compiler warnings. The allowance is
consumed and permits no retry.

The original implementation failure and ordinary audit RSS stop remain
failed attempts. Exact reconciliation pins both accepted tuples, both
failures, all four consumer-specific external qualification brackets,
the separately ordered type and closure inventories, and all nine frozen
predecessor manifests with their evidence.

The bounded endpoint is generation of the actual standard projective
chart section ring over the scalar map induced by the actual projective
structure morphism. It holds over every commutative ring and in every
projective dimension. Actual complex affine base change and
closed-immersion transport, bounded projective patches, and analytic
compactness of the actual complex fibre remain open. No full-repository
build or CI result is claimed.

## 1. The actual scalar map and section-generation endpoint

The implementation is
[`ProjectiveSectionGeneration`](../RequestProject/Archimedean/ProjectiveSectionGeneration.lean).
All new declarations are in `ArithCoh.Projective`, with ambient variables
`(R : Type) [CommRing R] (N : ℕ)`.

The base-scalar map is defined directly by the existing structure morphism
and literal sheaf restriction:

    def standardChartScalar (i : Fin (N + 1)) :
        R →+* Γ(space R N, standardOpen R N i) :=
      (resO (le_top : standardOpen R N i ≤ ⊤)).comp
        ((structureMap R N).appTop.hom.comp
          (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom)

Thus an element of `R` first becomes a global section on `Spec R` through
`ΓSpecIso.inv`, is pulled back along `structureMap R N`, and is restricted
to `standardOpen R N i`. This definition does not transport an algebra
structure from a homogeneous localization to the section ring.

The endpoint includes its exact local algebra instance:

    theorem coordinateSection_adjoin_top (i : Fin (N + 1)) :
        letI : Algebra R Γ(space R N, standardOpen R N i) :=
          (standardChartScalar R N i).toAlgebra
        Algebra.adjoin R (Set.range (coordinateSection R N i)) = ⊤

The coordinate sections are the existing actual sections `X_j / X_i`.
There is no `hSmooth`, domain, nontriviality, field, or `N = 1` hypothesis.
The statement includes `N = 0` and the zero coefficient ring. It does not
yet identify a section algebra obtained from complex base change or from
a closed immersion.

## 2. Exact scalar square and intermediate declaration types

The remaining five new theorem types are recorded below in their source
notation. Together with the definition and endpoint above, these are the
seven new declarations. Their pinned source supplies the complete proof
terms and unabridged binders.

    theorem standardChartScalar_apply (i : Fin (N + 1)) (r : R) :
        standardChartScalar R N i r =
          resO (le_top : standardOpen R N i ≤ ⊤)
            ((structureMap R N).appTop.hom
              ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom r))

    theorem basicOpen_ι_structureMap
        {f : MvPolynomial (Fin (N + 1)) R} {m : ℕ}
        (hf : f ∈ grading R N m) (hm : 0 < m) :
        (Proj.basicOpen (grading R N) f).ι ≫ structureMap R N =
          Proj.basicOpenToSpec (grading R N) f ≫
            Spec.map (CommRingCat.ofHom
              ((algebraMap (grading R N 0) (Away (grading R N) f)).comp
                (constants R N)))

    theorem standardChartScalar_eq_awayToSection
        (i : Fin (N + 1)) (r : R) :
        standardChartScalar R N i r =
          (Proj.awayToSection (grading R N) (X i)).hom
            (algebraMap (grading R N 0) (Away (grading R N) (X i))
              (constants R N r))

    theorem basicSectionRingEquiv_standardChartScalar
        (i : Fin (N + 1)) (r : R) :
        basicSectionRingEquiv R N (X i) (coordinate_mem R N i) one_pos
          (standardChartScalar R N i r) =
            algebraMap (grading R N 0) (Away (grading R N) (X i))
              (constants R N r)

    theorem basicSectionRingEquiv_coordinateSection
        (i j : Fin (N + 1)) :
        basicSectionRingEquiv R N (X i) (coordinate_mem R N i) one_pos
          (coordinateSection R N i j) = coordinateFraction R N i j

The general square holds for any homogeneous `f` of positive degree.
Its proof uses the actual `Proj.basicOpenIsoSpec`, `Proj.awayι`, and
`Proj.awayι_toSpecZero` compatibility with the projective structure
morphism. Applying global sections and `ΓSpecIso` naturality and then
specializing to `f = X i` identifies the genuine geometric scalar section
with the canonical section of the corresponding constant homogeneous
fraction.

`basicSectionRingEquiv` maps sections to the actual degree-zero homogeneous
localization. Its inverse is literally `Proj.awayToSection`. The two
compatibility lemmas identify geometric base scalars and coordinate
sections under this equivalence. The generation proof transfers the
already checked `coordinateFraction_adjoin_top` through its inverse.
For each degree-zero coefficient, `constants_bijective.surjective`
provides an element of `R`; the scalar-square theorem then proves its
section lies in the algebra generated over `standardChartScalar`.
Addition and multiplication use the actual ring equivalence operations.
No unrelated transported `R`-algebra on the localization or section ring
defines the section scalars.

The older `PNStructure` construction contains the same geometric square.
This module reconstructs the needed compatibility through already
qualified lightweight APIs, avoiding that larger import chain without
changing the morphism or strengthening the hypotheses.

## 3. Separate ordered type and named axiom inventories

The plain audit is
[`ProjectiveSectionGenerationAudit`](../RequestProject/Archimedean/ProjectiveSectionGenerationAudit.lean).
It imports the implementation and has no `module` header. Its ordered
`#check @...` and ordered `#print axioms ...` inventories are separately
pinned, each containing:

1. `ArithCoh.Projective.structureMap`
2. `ArithCoh.Projective.constants`
3. `ArithCoh.Projective.constants_bijective`
4. `ArithCoh.Projective.coordinateFraction`
5. `ArithCoh.Projective.coordinateSection`
6. `ArithCoh.Projective.coordinateFraction_adjoin_top`
7. `ArithCoh.Projective.basicSectionRingEquiv`
8. `ArithCoh.Projective.basicSectionRingEquiv_symm`
9. `ArithCoh.Projective.standardChartScalar`
10. `ArithCoh.Projective.standardChartScalar_apply`
11. `ArithCoh.Projective.basicOpen_ι_structureMap`
12. `ArithCoh.Projective.standardChartScalar_eq_awayToSection`
13. `ArithCoh.Projective.basicSectionRingEquiv_standardChartScalar`
14. `ArithCoh.Projective.basicSectionRingEquiv_coordinateSection`
15. `ArithCoh.Projective.coordinateSection_adjoin_top`

The first eight are existing declarations; the last seven are new.
The successful audit log contains all 15 ordered type displays and all
15 named closures. Each closure is exactly `propext`, `Classical.choice`,
and `Quot.sound`; the audit emitted no warnings or errors. The verifier
permits only subsets of these three axioms and retains any empty closure
as empty. Compiler logs may
abbreviate terms with `⋯`; pinned Lean sources provide the unabridged
declarations.

## 4. Focused compiler evidence and retained failures

The accepted implementation source SHA-256 is
`4b779b4c538095658b8906477982e03e00cd51f3d4398713cf68d519e5a02c88`.
Its [08:29:25 receipt](../verification/focused-runs/ProjectiveSectionGeneration-20261006T082925.json)
and [log](../verification/focused-runs/ProjectiveSectionGeneration-20261006T082925.log)
record exit zero, unchanged source and inputs, and five emitted artifacts.
The exact guard observed a peak RSS of 3,904,921,600 bytes and a clean owned
process-group drain at 08:29:45.653405 UTC. The accepted log is empty:
there are no compiler warnings or errors.

The [08:24:48 failed receipt](../verification/focused-runs/ProjectiveSectionGeneration-20261006T082448.json)
and [failed log](../verification/focused-runs/ProjectiveSectionGeneration-20261006T082448.log)
remain a failed attempt at source SHA-256
`e0b2a2e01f4b418b35490cca1d6d9232fd6c7f3bb4e5146642c7d31795d92f9c`.
Only the final adjoin-induction proof failed: its addition and
multiplication induction hypotheses still retained a trivial membership
premise in `⊤`. The geometric scalar-square declarations elaborated.
The repair clears that irrelevant premise before induction and introduces
no stronger assumption. The failed guard stopped after the concrete error,
observed peak RSS 3,895,279,616 bytes, and drained its owned group at
08:25:08.927341 UTC. Its exact source/input hashes, original receipt, log,
guard, and matching external qualification bracket are retained. No
separate failed-source snapshot was saved or is claimed.

The plain audit source SHA-256 is
`83e4353dd24463f41fd1dc7c9a933b6ea3af3c49befae93a6ae6809e1bb2231e`.
Its [08:32:17 ordinary receipt](../verification/focused-runs/ProjectiveSectionGenerationAudit-20261006T083217.json)
and [empty failed log](../verification/focused-runs/ProjectiveSectionGenerationAudit-20261006T083217.log)
record an RSS stop with no type or closure output. The observed peak was 4,850,425,856 bytes, above the ordinary
4,831,838,208-byte ceiling. No concrete Lean error was reported. The owned
process group drained at 08:32:27.882083 UTC. This second failed tuple and
its consumer-specific external bracket are retained separately.
After this measured ordinary failure, a fresh prospective allowance was
granted at 08:35:02 UTC for one attempt of this exact-source 15-target
audit under a 7,516,192,768-byte RSS ceiling. Its distinct
[08:36:47 successful receipt](../verification/focused-runs/ProjectiveSectionGenerationAudit-20261006T083647.json)
and [type and closure log](../verification/focused-runs/ProjectiveSectionGenerationAudit-20261006T083647.log)
record exit zero, the same unchanged audit source and recursive inputs,
and two emitted artifacts. The guard observed peak RSS 6,462,619,648 bytes
and a clean owned group drain at 08:37:17.693873 UTC. No concrete error,
interruption, or compiler warning occurred. The fresh allowance is
consumed. It preserves the ordinary admission threshold, live reserve,
180-second limit, and compiler locks. Its success does not reclassify the
failed ordinary attempt or authorize another run.

## 5. Exact external-import qualification and inherited provenance

The implementation directly imports the accepted local
`RequestProject.Archimedean.ProjectiveCoordinateGeneration` and the frozen
`RequestProject.ProjectiveTwists.BasicSectionLocalization` and
`RequestProject.Round4E.ProjectiveCurve`. The audit directly imports only
the implementation. The recursive frozen roots additionally include
`RequestProject.ProjectiveTwists.CoordinateRatios`.

The new consumer-specific manifest is
`.verification/projective-section-external/ProjectiveSectionGeneration.external-imports.json`,
SHA-256 `33ff077ef1262017eef980de5826cdf2f71fba491842cb87661a30f646cf6617`.
Its read-only helper is
`.verification/projective-section-external/verify_external_imports.py`,
SHA-256 `b32fabbf442282490b66d97b57124964002e54cb999b784435f9505ef09f87f3`.
These are private evidence paths, not public repository links.

The required frozen closure comprises 11 sources, three configuration
inputs, and 121 artifacts and sidecars. Every one is already contained
in the immutable external-v2 union of 18 sources, three configurations,
and 198 artifacts and sidecars. No additional frozen tuples, artifact
symlinks, or binary copies were introduced.

The immutable-v2 manifest and helper remain unchanged at SHA-256
`9f113069e6ea796ad028a240a95b95038986aae99a7731c7ec4c838db0129981`
and `46b0404cb2478922744b48041eeb3a071f415c6d87a94b51a4417741fdbdced3`.
The earlier coordinate-consumer manifest and helper remain unchanged at
SHA-256 `82d511cd7eb158218a861e9aac80a8f46d402a724f7dd179ec9114542fa17e63`
and `1de8a41ad2e1641e2adcf3e784efc4ce775976d7c07ba6348d3f8024bdca42f7`.
The new helper verifies both earlier qualifications, including the entire
immutable v2 tuple rather than only the new required subset.

The frozen imports inherit the exact successful S5B dependency closure
restored at frozen S6. They are not fresh standalone S6 focused compiler
receipts. Exact historical acceptance, build scope, initial/final source
and artifact hashes, and restored-module entries are checked, including
root entries 52 (`BasicSectionLocalization`), 56 (`CoordinateRatios`),
and 104 (`ProjectiveCurve`). The already accepted coordinate-generation
completion manifest and canonical receipt tuple are fixed inputs.
Public records contain no private Library identifiers or raw prompts.

The helper verifies complete literal direct-import lists, first-root
package-prefix selection, exact resolved artifact targets, and all local
dependency receipts, inputs, and emitted artifacts. Frozen source
provenance is explicit: source lookup selects the consumer package root
and does not claim fallback to the historical source root. The audit
qualification additionally requires the successful current implementation
tuple and its actual local artifact resolution.

Every accepted or failed attempt requires a pinned consumer-specific
qualification immediately before and after its exact guard. The captures
retain the complete section, coordinate, and immutable-v2 qualifications,
including dynamic consumer source hashes and every input, artifact,
resolution, and dependency-receipt datum. Pre/post comparison recursively
ignores only fields named `verified_at_utc`. All three qualification times
must precede the guard in the pre-capture and follow its completion in the
post-capture. Failed-source maps must match that failed attempt's exact
recorded input map; no other field is erased or weakened.

## 6. Fail-closed reconciliation and preservation boundary

The new verifier is `.verification/verify_projective_section_generation.py`.
Default and `--check-only` modes are read-only. They invoke no compiler,
guard, subprocess, ledger mutation, preservation helper, archive, or
publication action. Missing or changed source/input/artifact/receipt/log/
guard evidence, unexpected attempts, incomplete external brackets, and
unmatched type or closure inventories fail closed. The exact source, audit, evidence, and report cohort is frozen after
final compiler evidence and semantic review. `--write-manifest` also requires separate explicit
authorization and exclusively creates the new completion manifest; it
cannot overwrite an existing record.

All nine predecessor completion manifests remain frozen, including
`verification/PROJECTIVE_COORDINATE_GENERATION_2026-10-06.json`, SHA-256
`c3e7596928bd5e26688aa9d1a7e2def11e6c1e6e44cc325109f4b91479915c8a`.
The verifier rechecks their accepted source/input/artifact tuples and all
pinned evidence. Their finite determinant, local analytic, actual-point
topology, manifold, and homogeneous-localization generation scopes remain
unchanged.

The ordinary profile remains one compiler, 4,831,838,208-byte RSS ceiling,
8,589,934,592-byte admission threshold, 3,489,660,928-byte live reserve,
and 180-second time limit with existing locks. All predecessor exceptions
are consumed and authorize no new attempt. The fresh 08:35:02 UTC
allowance is restricted to one 15-target `ProjectiveSectionGenerationAudit`
at source SHA-256
`83e4353dd24463f41fd1dc7c9a933b6ea3af3c49befae93a6ae6809e1bb2231e`.
It permits no parallel compiler or packing helper and no automatic retry.
Its restricted wrapper has SHA-256
`0b367150f0f6f953c60c714e620306106707dd6d247bd748ace1927e0432795f`.
Its approval, consumed one-use marker, wrapper, exact guard, successful
terminal receipt, artifacts, and external bracket are all pinned by the
new verifier. The ordinary wrapper is unchanged.

At this handoff the 42 MiB preservation allocation records 43,470,848 bytes
used against 44,040,192 bytes, leaving 569,344 bytes. This report makes no
new allocation, archive, or publication claim. Any bounded checkpoint
reservation and preservation require their own exact preflight evidence.

## 7. Remaining construction

The original standard-chart geometric scalar compatibility and section
generation now have checked implementation and plain-audit evidence. The next algebraic bridge is
transport through the actual complex affine base change and closed
immersion. Bounded projective patches and `CompactSpace` for the actual
complex fibre remain unproved here.

Global coefficient-line and metric gluing, literal global Dolbeault forms
and complementary currents, integration transpose, harmonic reduction,
comparison with the finite integral model, geometric spectral cutoffs,
regularization, geometric analytic torsion, and Quillen comparison remain
downstream. The accepted finite Hermitian determinant transport is an
earlier separate finite-dimensional result. This algebraic section-ring
checkpoint does not provide any of those analytic constructions.
