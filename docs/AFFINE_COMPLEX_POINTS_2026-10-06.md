# Actual affine complex points: bounded implementation checkpoint

2026-10-06 UTC. Branch `iteration-11-sparkie-internal-dolbeault-determinant`.
Predecessor: published chart checkpoint `632d63035f0fd71d3f5bdd7e6cdcc4198c1e940b`,
extending the finite Hermitian work and checked S6
`e1af08190c8834e0d0b8c28a7532f9c060ae628b`.

## Acceptance status: complete bounded eight-module checkpoint

All **eight modules** are accepted: five implementation modules and three
named audits, with **63 standard-only axiom closures (27 + 28 + 8)**. This
includes the actual-fibre consumer and the full eight-declaration axiom audit
on the existing `complexFibreMap C σ`. Every accepted tuple has a successful
terminal focused receipt, unchanged source and inputs, checked emitted
artifacts, a successful qualified guard, and an empty owned process group.

The final actual-fibre audit required one separately and prospectively
approved exact-source 7 GiB attempt after its ordinary 4.5 GiB and one-use
6 GiB attempts hit their RSS ceilings. Those two failed attempts are
preserved as failures; neither was reclassified as accepted. The 7 GiB
attempt passed with peak RSS 6,499,540,992 bytes and all eight requested
standard-only closures. All allowances are consumed. The ordinary wrapper,
admission, reserve, time bound, locks, and predecessor checkpoints are
unchanged.

This is a bounded affine complex-point bridge. No full-repository build,
analytic atlas, analytic compactness, or global Dolbeault construction is
claimed. Publication and private restoration are separate operations.

## 1. Genuine affine algebra points and intrinsic evaluation topology

[`AffineComplexPoint`](../RequestProject/Archimedean/AffineComplexPoint.lean)
wraps an actual algebra homomorphism `S →ₐ[ℂ] ℂ`. Its topology is induced by
all evaluations `x ↦ (s ↦ x(s))` into the product of the usual complex spaces.
The algebra laws are real `AlgHom` laws. Neither a chosen presentation nor a
continuity assumption on a supplied point equivalence defines this topology.

`AffineComplexPoint.continuous_iff` characterizes continuity into this space
by continuity of every evaluation. `continuous_eval` proves continuity of
individual regular functions, and the injective evaluation map proves the
Hausdorff instance.

[`PresentationPointHomeomorph`](../RequestProject/Archimedean/PresentationPointHomeomorph.lean)
starts with an actual `Algebra.Presentation ℂ S ι σ`. It maps a point to its
values on the actual generators and proves the actual relations vanish.
Conversely, polynomial evaluation at a relation-zero descends through the
presentation kernel and quotient, then through the actual quotient algebra
isomorphism. The inverse is constructed, not supplied as data.

The two inverse identities are proved. Continuity in the forward direction
comes from generator evaluations. Inverse continuity comes from expressing
every regular function by its chosen polynomial representative. For finite
generator and relation index types, the endpoint is

    presentationPointHomeomorph P : AffineComplexPoint S ≃ₜ PresentationZeroLocus P

where `PresentationZeroLocus P` is literally the subtype of `ι → ℂ` satisfying
`∀ j, MvPolynomial.eval z (P.relation j) = 0`. The ambient topology is the
standard finite product topology on complex coordinates, equivalently the
usual Euclidean topology, and the zero locus has its subspace topology.
The homeomorphism depends explicitly on the presentation. Smoothness is not
a hypothesis or a conclusion of this bridge.

## 2. Genuine scheme-valued points and actual sheaf-section evaluation

[`AffineSchemePoint`](../RequestProject/Archimedean/AffineSchemePoint.lean)
works with an actual scheme morphism `f : X ⟶ Spec ℂ`, an open `U`, and
`hU : IsAffineOpen U` where affine identification is required. Its points are

    {p : Spec ℂ ⟶ U.toScheme // p ≫ U.ι ≫ f = 𝟙 (Spec ℂ)}.

These are actual `Spec ℂ`-valued points over the prescribed complex base.
The scalar map on `Γ(X,U)` is constructed from `f.appLE` and `ΓSpecIso`.
`affineSectionAlgebra f U` is precisely the algebra structure induced by this
map; no unrelated scalar instance is substituted.

Full faithfulness of `Spec` and the actual affine-open isomorphism construct
the section ring homomorphism of a point. The theorem
`affinePointSectionHom_eq_appTop` identifies it with genuine sheaf pullback:
`U.topIso.inv ≫ p.appTop ≫ ΓSpecIso.hom`. The over-base geometric equation is
proved equivalent to scalar compatibility, yielding an actual complex
algebra homomorphism. The inverse constructs the scheme morphism from that
algebra homomorphism and proves its over-base equation.

`AffineSchemePoint.sectionEvaluation` is defined directly by this sheaf map.
The point topology is induced by these evaluations into usual `ℂ`, without
referring to any chosen finite presentation. The equivalence with
`AffineSectionComplexPoint f U` is proved to be a homeomorphism by pointwise
agreement of the actual evaluations. This is an analytic evaluation topology
on the scheme-valued points, not an identification with the scheme's Zariski
topology.

## 3. Finite presentation is derived from the actual geometric map

[`AffineSectionPresentation`](../RequestProject/Archimedean/AffineSectionPresentation.lean)
requires `[LocallyOfFiniteType f]` and `hU : IsAffineOpen U`.
`spec_affineSectionScalarMap` identifies the spectrum of the actual scalar
map with `hU.fromSpec ≫ f`. Local finite type therefore gives finite type of
that scalar map. Since `ℂ` is a Noetherian field, finite presentation follows.

The resulting `affineSection_finitePresentation` concerns exactly
`affineSectionAlgebra f U`. `affineSectionPresentation` chooses actual
`Fin n`-indexed generators and `Fin m`-indexed relations of these same
sections. Composing the already constructed homeomorphisms gives

    affineSchemePointPresentationHomeomorph f hU :
      AffineSchemePoint f U ≃ₜ
        PresentationZeroLocus (affineSectionPresentation f hU).

The requisite section algebra instance is explicit in the declaration type.
Its coordinate theorem identifies each coordinate with actual evaluation
of the chosen section generator. Finite presentation is derived rather than
assumed as a new geometric input. No smoothness is needed.

## 4. Instantiation on the existing actual complex fibre

[`ComplexFibreAffinePoints`](../RequestProject/Archimedean/ComplexFibreAffinePoints.lean)
uses the existing `ProjectiveFlatRelativeCurve K`, a genuine embedding
`σ : K →+* ℂ`, and exactly `complexFibreMap C σ`. Its established algebraic
properness supplies local finite type. This invokes existing properness;
it does not claim analytic compactness.

`ComplexFibreAffinePoint C σ U` specializes the genuine over-base point type.
Its map to the existing `ComplexRationalPoint C σ` composes with the open
immersion, and injectivity follows from that immersion being a monomorphism.
This is an injective point map only; no global target topology or
open-embedding theorem is asserted.

`complexFibreAffineSections_finitePresentation` and
`complexFibreAffinePresentation` establish the actual finite section
presentation on each affine open. The endpoint
`complexFibreAffinePointHomeomorph` identifies these actual fibre points with
its literal finite polynomial zero locus. The `_apply` theorem identifies
the coordinates with actual fibre-section evaluations.

All five implementation modules, including this one, have successful focused
compiler receipts. The eight endpoint closures listed in
[`ComplexFibreAffinePointAudit`](../RequestProject/Archimedean/ComplexFibreAffinePointAudit.lean)
were separately emitted in the final accepted audit run. They are limited
to the same standard axiom set; successful implementation import alone was
not used as a substitute for this traversal.

## 5. Exact type, closure, and compilation evidence

Paths beginning `.verification/` below name private restoration evidence;
they are not public repository links. The public manifest retains their
local references and hashes without publishing raw authorization evidence.

The accepted audit logs contain the exact elaborated `#check` types,
hypotheses, and named `#print axioms` results:

- [PresentationPointAudit: 27 declarations](../verification/focused-runs/PresentationPointAudit-20261006T023553.log).
- [AffineSchemePointAudit: 28 declarations](../verification/focused-runs/AffineSchemePointAudit-20261006T024531.log).
- [ComplexFibreAffinePointAudit: 8 declarations](../verification/focused-runs/ComplexFibreAffinePointAudit-20261006T025055.log).

Each of those 63 closures contains only `propext`, `Classical.choice`, and/or
`Quot.sound`; some use fewer. The final log contains the exact elaborated
actual-fibre statements. Neither earlier failed actual-fibre audit emitted
its requested types or closures.

The eight accepted focused checks, each with source/input/artifact hashes,
exit 0, unchanged input tuple, successful guard, and drained owned group:

| Module | Accepted focused receipt | Guard peak RSS (bytes) |
| --- | --- | ---: |
| AffineComplexPoint | [023127](../verification/focused-runs/AffineComplexPoint-20261006T023127.json) | 1,504,092,160 |
| PresentationPointHomeomorph | [023248](../verification/focused-runs/PresentationPointHomeomorph-20261006T023248.json) | 1,616,646,144 |
| PresentationPointAudit | [023553](../verification/focused-runs/PresentationPointAudit-20261006T023553.json) | 2,674,135,040 |
| AffineSchemePoint | [023956](../verification/focused-runs/AffineSchemePoint-20261006T023956.json) | 1,855,856,640 |
| AffineSectionPresentation | [024503](../verification/focused-runs/AffineSectionPresentation-20261006T024503.json) | 1,895,882,752 |
| AffineSchemePointAudit | [024531](../verification/focused-runs/AffineSchemePointAudit-20261006T024531.json) | 3,175,239,680 |
| ComplexFibreAffinePoints | [024634](../verification/focused-runs/ComplexFibreAffinePoints-20261006T024634.json) | 3,901,566,976 |
| ComplexFibreAffinePointAudit | [025055](../verification/focused-runs/ComplexFibreAffinePointAudit-20261006T025055.json) | 6,499,540,992 |

The first seven accepted checks used the unchanged ordinary wrapper: 4.5 GiB RSS,
8 GiB admission, 3.25 GiB live reserve, 180-second bound, and one compiler.
Earlier source-elaboration failures remain historical, not accepted checks.

The two earlier actual-fibre audit failures are retained separately:

- [Ordinary attempt, 024710](../verification/focused-runs/ComplexFibreAffinePointAudit-20261006T024710.json):
  exit `-2`, guard peak **4,940,836,864 bytes**, zero log output. The sampled
  crossing was 4,940,312,576 bytes; sampled available memory was at least
  8,620,900,352 bytes. The ordinary guard (`.verification/guarded-hermitian-20261006T024710.json`)
  confirms terminal owned-child status and empty remaining group.
- [Fresh one-use 6 GiB attempt, 024859](../verification/focused-runs/ComplexFibreAffinePointAudit-20261006T024859.json):
  exit `-2`, peak **6,442,487,808 bytes**, above the exact 6,442,450,944-byte
  ceiling, zero log output. The one-use guard (`.verification/guarded-affine-point-audit6g-20261006T024859.json`)
  confirms the same clean drain. It does not qualify as a successful check.

The second run was separately approved at 02:48:32 UTC for only the unchanged
eight-target audit source
`f4d83fdf0c7bbb56ece264b4a12c683f8dcdf8f37ed6657c5390f299a81ce7f3`.
Its approval (`.verification/AFFINE_POINT_AUDIT_6G_APPROVAL.json`) and
consumed marker (`.verification/AFFINE_POINT_AUDIT_6G_ONE_USE.json`) preserve
the exact resource and one-attempt scope. The previous 32-target algebraic
audit allowance remains separately consumed and unchanged. Neither allowance
is available for reuse.

The final 7 GiB approval (`.verification/AFFINE_POINT_AUDIT_7G_APPROVAL.json`)
was issued at **02:50:32 UTC**, prospectively and only for the same unchanged
eight-target source. The single-use marker (`.verification/AFFINE_POINT_AUDIT_7G_ONE_USE.json`)
was consumed at 02:50:55 UTC. The accepted guard (`.verification/guarded-affine-point-audit7g-20261006T025055.json`)
completed at **02:51:25.813774 UTC**, exit 0, peak RSS **6,499,540,992 bytes**,
minimum sampled available memory **8,304,091,136 bytes**, with no stop signal,
error, or remaining owned process. The 8 GiB threshold is an admission
condition; the unchanged live reserve is 3.25 GiB. The observed run remained
within that live reserve rule and its 7 GiB RSS ceiling. This is one
source-specific exception, not a changed general resource profile. It is
now consumed and permits no automatic retry.

The frozen actual-fibre audit source still says that its traversal must be
checked under the ordinary resource profile. That is the original intended
profile, and it was attempted. The historical comment does not describe the
final successful execution: after the two retained RSS stops, the unchanged
source was checked under the fresh, prospectively approved 7 GiB audit-only
exception above. Its approved source hash was preserved; no broader or
inherited exception is implied.

## 6. External inputs and fail-closed reconciliation

The focused runner covers recursive sources only under this consumer root.
The actual-fibre implementation and audit additionally depend on frozen S6
inputs. The pinned external-import v2 manifest (`.verification/archimedean-external/AlgebraicFibres.external-imports.v2.json`)
and read-only v2 verifier (`.verification/archimedean-external/verify_external_imports_v2.py`)
cover 18 external sources, three configuration files, 198 artifact/sidecar
entries, exact symlink targets, compiler identity, and Lean's package-prefix
resolution. Direct v2 pre/post records bracket the accepted actual-fibre
implementation, both failed audit attempts, and the final accepted audit:

- `ComplexFibreAffinePoints-20261006T0246.{pre,post}.json`
- `ComplexFibreAffinePointAudit-20261006T0247.{pre,post}.json`
- `ComplexFibreAffinePointAudit-20261006T0248.{pre,post}.json`
- `ComplexFibreAffinePointAudit-20261006T0250.{pre,post}.json`

These records reside beside the external v2 verifier. A cwd-only unchanged
input assertion is not external-input qualification.

The new complete-cohort verifier (`.verification/verify_affine_points_complete.py`)
recomputes the exact recursive local inputs and accepted artifacts, requires
byte-identical canonical/run receipts, matches each receipt to its own
successful guard and owned-child drain, checks the exact 27/28/8 audit target
lists and standard-only closures, and requires matching v2 captures to
bracket both actual-fibre checks. It re-runs only the pinned read-only
external verifier; it never starts Lean, Lake, or another subprocess.
An exceptional guard is eligible only for the separately pinned exact-source
final 7 GiB approval, wrapper, and single-use marker, with prospective
timestamps and both earlier failed attempts preserved. The consumed 6 GiB
records and wrapper are hash-pinned separately. Neither failed run qualifies.

All checks must pass before the verifier writes the new
`verification/AFFINE_COMPLEX_POINTS_2026-10-06.json`. It never rewrites an
older manifest. Its `--check-only` mode creates no files. The completed
reconciliation checks all eight accepted module tuples and all 63 closures;
the generated manifest records their exact source, recursive local input,
artifact, log, receipt, guard, and external qualification hashes. A previous
read-only reconciliation correctly stopped while the final canonical audit
receipt was still missing; no premature completion manifest was written.

The frozen 13-module chart manifest remains SHA-256
`0299f45aef050e2f6aaf2f68aafe8fd666edd8da7ce3c38d7719f6494f5d5e5d`.
The frozen 19-module finite Hermitian manifest remains SHA-256
`98f4b4e598826bdeddf8766026183e8f1be29968edaa88947f725d1ec97e3f28`.
Their accepted sources and artifacts are also checked unchanged. The ordinary
wrapper remains SHA-256
`847e4bdb7a1aacfb6f63ff52315295d60cd989791b3fb2a3018d4a1ff3ecc0dd`.

## 7. Precise remaining obligations and downstream scope

1. Prove the compatibility of section-evaluation topologies under affine-open
   restriction and overlap, and the required open-embedding results. Build
   the global analytic topology on actual complex-rational points from this
   affine data.
2. Derive suitable submersive local presentations under the required actual
   smoothness hypotheses and prove the dimension-one chart statement. An
   arbitrary finite presentation obtained here need not be submersive and
   need not have one-dimensional implicit coordinates. The earlier local
   polynomial solver does not discharge these obligations by itself.
3. Construct compatible charts and transition maps, a global analytic atlas,
   and the analytification/properness bridge needed for analytic compactness.
4. Analytify and glue the actual coefficient line, holomorphic transitions,
   geometric metrics, and conjugation data. Then glue the literal local
   Dolbeault/current operators and pairings with the required support and
   transpose conventions.

The finite Hermitian determinant mechanism, local chart calculus, actual
Dolbeault/current construction, harmonic/integral comparison, geometric
spectral cutoffs, regularization, and Quillen comparison remain distinct
stages. This point bridge advances a geometric prerequisite. It constructs
none of the last four stages and supplies no analytic-torsion scalar.
Existing finite-model, S6 trace/codifferent, theta, CUBE/MUM, and coefficient
pullback definitions remain unchanged.
