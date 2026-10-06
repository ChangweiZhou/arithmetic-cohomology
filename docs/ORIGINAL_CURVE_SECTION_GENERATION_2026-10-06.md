# Coordinate-section generation on the original projective curve

2026-10-06 UTC. Branch `iteration-11-sparkie-internal-dolbeault-determinant`.
Published predecessor `aa9cdd91ea0be82a0359a96ad25ba788d6ace9ff`, after checked
S6 `e1af08190c8834e0d0b8c28a7532f9c060ae628b`.

## Acceptance status: complete bounded two-module checkpoint

**One implementation and one plain audit passed, with 13 checked type
displays and 13 named standard-only axiom closures.** The implementation
passed its ordinary run at 09:07:06 UTC. The audit passed under a fresh
prospective exact-source one-use 7 GiB allowance, peaking at 6,488,997,888
bytes; its owned process group drained at 09:10:25.618914 UTC without a
concrete error or interruption. Both successful source and recursive-input
tuples were unchanged, and both logs contain no warnings. The allowance is
consumed and permits no retry.

The first implementation failure and the ordinary audit RSS stop remain
failed attempts. The completion verifier reconciles both accepted tuples,
both failures, all four complete consumer-specific external brackets, the
separately ordered type and closure inventories, and all ten frozen
predecessor manifests. No full-repository build or CI result is claimed.

The bounded endpoint is affineness and coordinate-section generation on the
actual original arithmetic curve's inverse images of the standard projective
charts. The scalar action is defined by the actual curve morphism `C.f` and
identified with the pulled-back projective action using `C.overBase`. There is
no added smoothness or dimension hypothesis. The existing
`ProjectiveFlatRelativeCurve K` input retains its inherited flatness and
`relDimOne` fields; those two fields are unused by this bounded argument.
Complex base change, bounded projective patches, and compactness of the actual
complex fibre remain outside this tranche.

## 1. Exact original-curve objects and hypotheses

The implementation is
[`OriginalCurveSectionGeneration`](../RequestProject/Archimedean/OriginalCurveSectionGeneration.lean).
Its seven new declarations are in
`ArithCoh.Curves.ProjectiveFlatRelativeCurve`, with ambient binders
`{K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K)`.
The ring of scalars is the actual ring of integers `𝓞 K`; the index
`i : Fin (C.dimension + 1)` selects a standard ambient projective chart.

The chart, scalar map, and coordinate sections have these exact source types
and definitions:

    def curveStandardOpen (i : Fin (C.dimension + 1)) : C.X.Opens :=
      C.embedding ⁻¹ᵁ Projective.standardOpen (𝓞 K) C.dimension i

    def curveChartScalar (i : Fin (C.dimension + 1)) :
        𝓞 K →+* Γ(C.X, C.curveStandardOpen i) :=
      (resO (le_top : C.curveStandardOpen i ≤ ⊤)).comp
        (C.f.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of (𝓞 K))).inv.hom)

    def curveCoordinateSection (i j : Fin (C.dimension + 1)) :
        Γ(C.X, C.curveStandardOpen i) :=
      C.embedding.app (Projective.standardOpen (𝓞 K) C.dimension i)
        (Projective.coordinateSection (𝓞 K) C.dimension i j)

Thus the chart is literally the inverse image under the given embedding
`C.embedding`, and each coordinate is literally the pullback of `X_j / X_i`.
A scalar first becomes a global section on `Spec (𝓞 K)` through
`ΓSpecIso.inv`, is pulled back through `C.f`, and is then restricted to this
actual open of `C.X`. A transported algebra structure is not used to define
that scalar map.

## 2. Four bounded endpoints

The exact source statements are:

    theorem curveStandardOpen_isAffine (i : Fin (C.dimension + 1)) :
        IsAffineOpen (C.curveStandardOpen i)

    theorem curveSectionPullback_surjective (i : Fin (C.dimension + 1)) :
        Function.Surjective
          (C.embedding.app (Projective.standardOpen (𝓞 K) C.dimension i))

    theorem curveSectionPullback_standardChartScalar (i : Fin (C.dimension + 1)) :
        (C.embedding.app (Projective.standardOpen (𝓞 K) C.dimension i)).hom.comp
            (Projective.standardChartScalar (𝓞 K) C.dimension i) =
          C.curveChartScalar i

    theorem curveCoordinateSection_adjoin_top (i : Fin (C.dimension + 1)) :
        letI : Algebra (𝓞 K) Γ(C.X, C.curveStandardOpen i) :=
          (C.curveChartScalar i).toAlgebra
        Algebra.adjoin (𝓞 K) (Set.range (C.curveCoordinateSection i)) = ⊤

The affineness and surjectivity arguments use `C.closed`, the given
closed-immersion instance. The first applies `IsAffineOpen.preimage` to the
already checked affine standard projective open. The second applies
`Scheme.Hom.app_surjective` on that affine open. Neither endpoint assumes
that an arbitrary section pullback is surjective.

The scalar square is equality of ring homomorphisms, rather than an assumed
algebra-instance compatibility. Its proof rewrites the actual structural
identity `C.overBase`, uses `Scheme.Hom.comp_appTop`, and applies sheaf
naturality to the inclusion of the standard open into the top open, hence
to restriction of global sections to that chart.
Consequently the generated algebra uses exactly
`(C.curveChartScalar i).toAlgebra`.

For generation, surjectivity lifts an arbitrary curve-chart section to an
ambient projective-chart section. The accepted
`Projective.coordinateSection_adjoin_top` generates that ambient section.
Adjoin induction sends each coordinate through the literal pullback,
identifies base scalars through the proved scalar square, and preserves
addition and multiplication through the actual section-ring map. This gives
the original curve's entire chart section ring, not merely the image of an
unproved or independently chosen coordinate presentation.

## 3. Ordered type and named axiom inventories

The plain audit is
[`OriginalCurveSectionGenerationAudit`](../RequestProject/Archimedean/OriginalCurveSectionGenerationAudit.lean).
It imports the implementation and has no `module` header. Its separately
ordered `#check @...` and `#print axioms ...` inventories each contain these
13 distinct targets:

1. `ArithCoh.Curves.ProjectiveFlatRelativeCurve`
2. `ArithCoh.Projective.standardOpen_isAffine`
3. `AlgebraicGeometry.IsAffineOpen.preimage`
4. `AlgebraicGeometry.Scheme.Hom.app_surjective`
5. `ArithCoh.Projective.standardChartScalar`
6. `ArithCoh.Projective.coordinateSection_adjoin_top`
7. `ArithCoh.Curves.ProjectiveFlatRelativeCurve.curveStandardOpen`
8. `ArithCoh.Curves.ProjectiveFlatRelativeCurve.curveChartScalar`
9. `ArithCoh.Curves.ProjectiveFlatRelativeCurve.curveCoordinateSection`
10. `ArithCoh.Curves.ProjectiveFlatRelativeCurve.curveStandardOpen_isAffine`
11. `ArithCoh.Curves.ProjectiveFlatRelativeCurve.curveSectionPullback_surjective`
12. `ArithCoh.Curves.ProjectiveFlatRelativeCurve.curveSectionPullback_standardChartScalar`
13. `ArithCoh.Curves.ProjectiveFlatRelativeCurve.curveCoordinateSection_adjoin_top`

The first six are reused declarations; the last seven are new. The successful
audit log contains all 13 ordered type displays and all 13 named closures.
Each closure is exactly `propext`, `Classical.choice`, and `Quot.sound`,
including the existing curve structure. The audit emitted no warnings or
errors. The verifier requires each unique ordered output to match its source
inventory exactly, permits only subsets of those three axioms, and retains
any empty closure as empty. Pretty-printed logs may contain `⋯`; the pinned
sources retain the unabridged declarations.

## 4. Focused compiler evidence and retained failures

The accepted implementation source SHA-256 is
`39bf004c604b7667dad278d4140d149954119c4051be5cf567e67caf1cad7cb8`.
Its [09:06:46 receipt](../verification/focused-runs/OriginalCurveSectionGeneration-20261006T090646.json)
and [empty successful log](../verification/focused-runs/OriginalCurveSectionGeneration-20261006T090646.log)
record exit zero, unchanged source and inputs, and five emitted artifacts.
The ordinary guard observed peak RSS 3,900,563,456 bytes and a clean owned
group drain at 09:07:06.249106 UTC. The actual compiler completed at
09:07:06.237477 UTC without warnings or errors.

The [09:04:50 failed receipt](../verification/focused-runs/OriginalCurveSectionGeneration-20261006T090450.json)
and [failed log](../verification/focused-runs/OriginalCurveSectionGeneration-20261006T090450.log)
remain a failed attempt at source SHA-256
`0570cfa566528a93f46a9d0bce853351d90cbc2838992605aa03e6c932dac971`.
Its only concrete error was typeclass inference for the final
`Subalgebra.algebraMap_mem` call after the chart type had been unfolded.
The repair specifies the existing target ring explicitly as
`Γ(C.X, C.curveStandardOpen i)`. It changes no declaration type, scalar map,
or hypothesis. The guard stopped after the concrete error, observed peak
RSS 3,879,772,160 bytes, and drained at 09:05:10.155994 UTC. The exact failed
source/input hashes, receipt, log, guard, and complete external bracket are
retained; no separately saved failed-source snapshot is claimed.

The audit source SHA-256 is
`a96212147dae55c7928801aa05de41a5032b670c5c803aaf009e18c3bad67a51`.
Its [09:07:30 ordinary receipt](../verification/focused-runs/OriginalCurveSectionGenerationAudit-20261006T090730.json)
and [empty failed log](../verification/focused-runs/OriginalCurveSectionGenerationAudit-20261006T090730.log)
record an RSS stop with no type or closure output and no concrete Lean error.
Observed peak RSS was 4,873,142,272 bytes, above the ordinary
4,831,838,208-byte ceiling. The owned group drained at 09:07:40.465160 UTC.
This failed exact tuple and its complete external bracket remain distinct.

After that measured failure, a fresh prospective allowance was granted at
09:08:26 UTC for one attempt of this exact-source 13-target audit under a
7,516,192,768-byte ceiling. The distinct
[09:09:55 successful receipt](../verification/focused-runs/OriginalCurveSectionGenerationAudit-20261006T090955.json)
and [type and closure log](../verification/focused-runs/OriginalCurveSectionGenerationAudit-20261006T090955.log)
record exit zero, unchanged source and recursive inputs, and two emitted
artifacts. The guard observed peak RSS 6,488,997,888 bytes and a clean owned
group drain at 09:10:25.618914 UTC, without a signal, concrete error, or
interruption. There are no compiler warnings. The allowance is consumed;
the successful attempt does not reclassify the ordinary failure.

The ordinary profile remains one compiler, a 4,831,838,208-byte RSS ceiling,
8,589,934,592-byte admission threshold, 3,489,660,928-byte live reserve, and
180-second time limit with unchanged locks. The fresh allowance preserves
the admission threshold, reserve, and time limit, permits no parallel
compiler or packing helper, and permits no automatic retry. Its restricted
wrapper SHA-256 is
`a7596032572782670bb55f4c2709f9f27c042d27b9bf73b7f179cbae35b47903`.
The exact approval, consumed marker, wrapper, guard, terminal receipt,
artifacts, and external bracket are pinned. All earlier exceptions remain
consumed and authorize no attempt in this tranche.

## 5. External-import qualification and immutable predecessors

The new implementation directly imports the accepted local
`RequestProject.Archimedean.ProjectiveSectionGeneration`; the plain audit
directly imports only the new implementation. The local recursive closure
also contains the accepted `ProjectiveCoordinateGeneration` module. The
frozen roots remain `RequestProject.ProjectiveTwists.CoordinateRatios`,
`RequestProject.ProjectiveTwists.BasicSectionLocalization`, and
`RequestProject.Round4E.ProjectiveCurve`.

The consumer-specific manifest is
`.verification/original-curve-section-external/OriginalCurveSectionGeneration.external-imports.json`,
SHA-256 `d99621b4dda022ad41c9ab62949ca7c14bf2dea3d33858877057ea1074f796bb`.
Its read-only helper is
`.verification/original-curve-section-external/verify_external_imports.py`,
SHA-256 `c9069dc88067503327ef4a9b0517bdbb2fc9702b4d4a28bade0cc41a98f18020`.
These private evidence paths are not public repository links.
The required frozen closure is the
same 11 sources, three configuration inputs, and 121 artifacts and sidecars
already qualified for projective section generation. The immutable-v2 union
contains 18 sources, three configurations, and 198 artifacts and sidecars.
No new frozen tuple, artifact symlink, or binary copy is required.

The new helper pins both local predecessor completion and canonical
source/input/artifact receipt tuples. It rechecks the immutable
section, coordinate, and complete-v2 qualifications. Their fixed hashes are:

- Section-consumer manifest:
  `33ff077ef1262017eef980de5826cdf2f71fba491842cb87661a30f646cf6617`
- Section-consumer helper:
  `b32fabbf442282490b66d97b57124964002e54cb999b784435f9505ef09f87f3`
- Coordinate-consumer manifest:
  `82d511cd7eb158218a861e9aac80a8f46d402a724f7dd179ec9114542fa17e63`
- Coordinate-consumer helper:
  `1de8a41ad2e1641e2adcf3e784efc4ce775976d7c07ba6348d3f8024bdca42f7`
- Immutable-v2 manifest:
  `9f113069e6ea796ad028a240a95b95038986aae99a7731c7ec4c838db0129981`
- Immutable-v2 helper:
  `46b0404cb2478922744b48041eeb3a071f415c6d87a94b51a4417741fdbdced3`

Frozen imports inherit the exact successful S5B closure restored at frozen
S6. They are not newly compiled standalone S6 focused receipts. Historical
acceptance, build scope, original and restored sources and artifacts, and
restored-module entries remain exact. Source selection follows the first
package prefix; no fallback to a historical source root is claimed. The
audit additionally requires the actual accepted new implementation and
its local artifacts before compilation.

Every actual attempt retains its own exact consumer-specific pre/post
qualification bracket. Comparison recursively ignores only fields named
`verified_at_utc`; all four nested qualification times temporally bracket
the actual guard. For the first failed implementation attempt, its exact
recorded input map determines the historical consumer source hashes and
each literal source-resolution hash; the corresponding source-resolution
digest is recomputed. Every source path and all other fields remain exact.

The complete private qualification files and their hashes are retained.
The public completion record uses an explicit whitelist of source, import,
receipt, resolution, and qualification facts, together with the digest of
the full timestamp-normalized qualification. Only the published predecessor
commit and handoff hash are included from private handoff metadata.
The complete private pre/post comparisons retain all non-time fields,
including private provenance; the public record contains no private
Library identity or raw prompt.

All ten predecessor completion manifests remain immutable, including
`verification/PROJECTIVE_SECTION_GENERATION_2026-10-06.json`, SHA-256
`e6d7d07edb4f4cbf6028df489a018f4c8a812420a50278f862d732f59bbb6ff1`.
The section report, verifier, and handoff remain fixed at SHA-256
`75055b912fb43405979301687761b764b28b62c63285f31d8eb6cc8ce46b4035`,
`6e57e8033990f0a2f37df4ed79366605c7dc541a839294f088e1337b05e42bc8`,
and `0c5c4537350daf11c3aa1dc7dba5b447ef28bf6f8e4e101da89320dd1edfe69c`.
The new completion verifier rechecks all predecessor accepted sources,
recursive inputs, emitted artifacts, and pinned evidence. Public records
contain no private Library identifiers or raw prompts.

## 6. Fail-closed completion boundary

The new verifier is `.verification/verify_original_curve_section_generation.py`.
Default and `--check-only` modes are read-only. They invoke no compiler,
subprocess, guard, ledger mutation, preservation helper, archive, or
publication action. Missing, changed, nonterminal, or unfrozen exact evidence
fails closed. Accepted and failed receipts and guards must all be reconciled,
and each must have a matching pinned external bracket. Source and output
type/closure inventories are ordered and duplicate-free.

The exact source, audit, evidence, and report cohort is frozen after final
compiler evidence and independent review. `--write-manifest` additionally
requires separately explicit authorization and exclusively creates the new
completion record. It cannot overwrite an existing manifest. This report
makes no preservation-allocation, archive, or publication claim.

## 7. Remaining construction

Complex affine base change remains the next separate algebraic bridge.
Bounded projective patches and analytic compactness of the actual complex
fibre remain unproved here. This tranche introduces no new smoothness or
relative-dimension theorem and discharges no conditional analytic hypotheses
from earlier checkpoints.

Global coefficient-line and metric gluing, literal global Dolbeault forms
and complementary currents, the integration transpose identity, harmonic
reduction, finite integral-model comparison, geometric spectral cutoffs,
regularization, geometric analytic torsion, and Quillen comparison remain
downstream. Previously accepted finite Hermitian determinant transport
retains its finite-dimensional scope.
