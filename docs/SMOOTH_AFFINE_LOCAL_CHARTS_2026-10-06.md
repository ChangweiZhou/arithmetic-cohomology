# Actual smooth affine-local charts: bounded checkpoint

2026-10-06 UTC. Branch `iteration-11-sparkie-internal-dolbeault-determinant`.
Predecessor affine-point commit `604e3df8005bee22a88bf503693273cf13437270`
(tree `fb364a1273d28ed427edd47c1c1ec757df3c2a6e`), following the published
chart checkpoint `632d63035f0fd71d3f5bdd7e6cdcc4198c1e940b` and checked S6
`e1af08190c8834e0d0b8c28a7532f9c060ae628b`.

## Acceptance status: complete bounded twelve-module checkpoint

**All twelve modules are accepted: eight implementation modules and four
named audits, with 84 standard-only closures (3 + 18 + 61 + 2).** The
actual-fibre local-chart implementation passed its first focused check.
The final two-target audit passed under a fresh, prospectively approved,
exact-source one-use 7 GiB allowance after its ordinary 4.5 GiB attempt
hit the RSS guard before emitting declaration types or closures.

The failed ordinary audit and three earlier source-elaboration failures
remain failures with their original evidence. The new allowance is now
consumed. All prior allowances remain consumed and unchanged; none was
reused. The ordinary wrapper and its general resource profile are unchanged.

The complete reconciliation passes for all twelve exact receipt/source/input/
artifact/guard tuples, all 84 named closures, and the matching runtime-v2
brackets. The new [completion manifest](../verification/SMOOTH_AFFINE_LOCAL_CHARTS_2026-10-06.json)
records the evidence. No full-repository build, publication, or private
restoration is asserted by this report.

## 1. Governing geometric hypothesis and exact endpoint

The hypothesis is explicit:

    hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C).

Here `K` is a number field, `C : ProjectiveFlatRelativeCurve K`, and
`σ : K →+* ℂ`. The existing base-change theorem supplies smooth relative
dimension one for the same constructed `complexFibreMap C σ`. Smoothness
is not inferred from S6 LCI, algebraic properness, or flatness.

The focused-checked endpoint in
[`ComplexFibreLocalChart`](../RequestProject/Archimedean/ComplexFibreLocalChart.lean)
is `ArithCoh.Archimedean.complexFibre_exists_affineLocalChart`:

    theorem complexFibre_exists_affineLocalChart
        (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
        (p : ComplexRationalPoint C σ) :
        ∃ (U : (complexFibre C σ).Opens) (_ : IsAffineOpen U)
          (q : ComplexFibreAffinePoint C σ U)
          (e : OpenPartialHomeomorph (ComplexFibreAffinePoint C σ U) ℂ),
          ComplexFibreAffinePoint.toComplexRationalPoint C σ U q = p ∧
          q ∈ e.source ∧ e q = 0 ∧
          ∀ s : Γ(complexFibre C σ, U),
            AnalyticOnNhd ℂ
              (fun z => AffineSchemePoint.sectionEvaluation
                (complexFibreMap C σ) (e.symm z) s)
              e.target

Thus the selected affine neighborhood carries the actual lifted point,
its map back to the original rational point, a genuine open partial
homeomorphism to ℂ, the source membership and zero-center identities, and
analytic inverse evaluation of every actual section throughout one and the
same open target. The topology on the source is the existing intrinsic
section-evaluation topology on that selected affine point space.

Neither a manifold structure nor a chart is an input to the endpoint.
No manifold instance is installed on the point wrapper, so this report does
not claim `DifferentiableOn` into that wrapper. The proved analytic statements
are coordinate-valued and regular-section-valued inverse evaluations.

## 2. The actual scalar algebra and submersive presentation

[`SmoothAffinePresentation`](../RequestProject/Archimedean/SmoothAffinePresentation.lean)
proves `exists_affineSection_standardSmoothOfRelativeDimension` for an
actual `f : X ⟶ Spec ℂ`, `[SmoothOfRelativeDimension n f]`, and `x : X`.
The selected `U` is affine and contains `x`. Standard smoothness is proved
for precisely `affineSectionAlgebra f U`, the section scalar map inherited
from the predecessor's `f.appLE` and `ΓSpecIso` construction.

The proof uses the actual smooth local presentation theorem. The base open
is the whole `Spec ℂ` because it contains the image point and the underlying
space is subsingleton. The standard-smooth scalar statement is transported
through `(Scheme.ΓSpecIso (CommRingCat.of ℂ)).symm` using
`RingHom.isStandardSmoothOfRelativeDimension_respectsIso.right`. An unrelated
complex algebra structure is never substituted for the geometric one.

[`SmoothAffinePointPresentation`](../RequestProject/Archimedean/SmoothAffinePointPresentation.lean)
proves `exists_affineSchemePoint_of_mem` by the actual open-immersion lift.
For a genuine `p : Spec ℂ ⟶ X` with `p ≫ f = 𝟙`, it constructs
`q : AffineSchemePoint f U` and proves `q.1 ≫ U.ι = p`.
Its `exists_affineSchemePoint_submersivePresentation` then extracts finite
index types `ι`, `ρ`, an actual
`P : Algebra.SubmersivePresentation ℂ Γ(X,U) ι ρ`, and `P.dimension = n`.
This uses the newly selected smooth neighborhood. The previously constructed
arbitrary finite presentation is unchanged and is not declared submersive.

[`ComplexFibreSmoothPresentation`](../RequestProject/Archimedean/ComplexFibreSmoothPresentation.lean)
specializes these constructions to `complexFibreMap C σ` through
`complexFibreMap_smoothOfRelativeDimensionOne C σ hSmooth`. Its theorem
`complexFibre_exists_affinePoint_submersivePresentation` retains `U`, `q`,
the equality to the original point, the actual section algebra, the finite
submersive presentation, and its dimension-one equality.

## 3. Nonredundant complementary polynomial coordinates

[`PresentationComplement`](../RequestProject/Archimedean/PresentationComplement.lean)
defines the free variables as the literal complement of the image of the
injective distinguished-variable map `P.map`. It proves an index equivalence
`PresentationComplement P ⊕ ρ ≃ ι` and the corresponding continuous linear
coordinate splitting

    (ι → ℂ) ≃L[ℂ] ((PresentationComplement P → ℂ) × (ρ → ℂ)).

The selected directions of the inverse split agree exactly with the
previously accepted `coordinateInclusion P.map`; the free directions are
not duplicated among the implicit variables. The cardinality theorem
`presentationComplement_card` proves `Nat.card (PresentationComplement P) =
P.dimension`. Only an actual equality `P.dimension = 1` yields
`presentationComplementLine`, a continuous linear equivalence of the free
coordinate space with ℂ.

[`PolynomialComplementImplicit`](../RequestProject/Archimedean/PolynomialComplementImplicit.lean)
uses the actual polynomial family

    (u,v) ↦ (j ↦ eval (z + coordinateSplit.symm (u,v)) (P.relation j)).

The chain-rule derivative is constructed from the actual polynomial
derivative. Its selected partial derivative is proved equal to
`presentationDerivativeMinor`, whose bijectivity comes from the genuine
submersive presentation. `contDiff_presentationComplementFamily` establishes
`ContDiff ℂ ω`, not merely smoothness or a one-point differentiability
claim. `isContDiffImplicitAt_presentationComplement` therefore applies the
analytic implicit-function theorem to this nonredundant family.

`presentationAmbientChart` is a genuine ambient `OpenPartialHomeomorph`
whose second component is exactly the relation tuple. Its center lies in
its source and maps to zero. `presentationCoordinateInverse` is its chosen
ambient inverse on the zero-equation slice. Its analyticity at zero is
proved from the implicit theorem; the next restriction supplies the
neighborhood-wide statement.

## 4. Literal zero slice, actual open sets, and both inverse identities

[`ImplicitZeroSliceChart`](../RequestProject/Archimedean/ImplicitZeroSliceChart.lean)
is a generic topological adapter. Given an actual
`e : OpenPartialHomeomorph X (A × B)` and a point of its literal zero slice,
it constructs an `OpenPartialHomeomorph` from
`{x : X // (e x).2 = 0}` to `A`. Its sets are precisely

    source = {z | z.val ∈ e.source}
    target = {u | (u, 0) ∈ e.target}.

Their openness is proved by preimages under the subtype map and
`u ↦ (u,0)`. The maps send these sets into each other; continuity and both
inverse laws are proved on them. The inverse agrees with `e.symm (u,0)`
on the target, where zero-fibre membership follows from the ambient right
inverse law. Outside the target, a supplied actual zero-slice point is an
honest total-function fallback. No off-target inverse or zero-fibre claim
is made. This adapter by itself remains conditional on the supplied ambient
open partial homeomorphism.

[`PolynomialZeroLocusChart`](../RequestProject/Archimedean/PolynomialZeroLocusChart.lean)
discharges that condition for the actual polynomial family. The ambient
zero slice is identified by an actual homeomorphism with
`PresentationZeroLocus P.toPresentation`, the literal subtype satisfying
every actual polynomial relation. `presentationZeroLocusChartRaw` retains
the above source and target with the actual ambient inverse coordinates.

## 5. One common open target with analytic inverse evaluations

The final `presentationZeroLocusChart` restricts the raw chart's target to

    {u | (u, 0) ∈ (presentationAmbientChart P x).target} ∩
    {u | AnalyticAt ℂ (presentationCoordinateInverse P x) u}.

The second set is open by `isOpen_analyticAt`; the center belongs to it by
the actual implicit-function proof. The restricted source is the original
source intersected with the preimage of this same analytic locus. The
restricted chart remains an `OpenPartialHomeomorph`; it has the actual
left and right inverse laws, contains the center, and its target contains
zero. This is a construction of a nonempty open target, not an assumption
that the desired inverse is analytic somewhere.

`analyticOnNhd_presentationZeroLocusChart_symm_val` proves analyticity of the
inverse's ambient coordinates throughout that target. The predecessor's
actual `presentationPointHomeomorph` transfers the chart to algebra points.
For every `s : S`, inverse evaluation is identified with polynomial
evaluation of the actual representative `P.σ s`; composition proves
`analyticOnNhd_presentationAffinePointChart_symm_eval` for every section on
the same target. The one-dimensional continuous linear coordinate change
preserves this neighborhood-wide analyticity in
`analyticOnNhd_presentationAffinePointLineChart_symm_eval`.

Finally, the actual affine scheme-point homeomorphism transfers the chart
to `ComplexFibreAffinePoint C σ U`. Its equality of genuine sheaf-section
evaluations supplies the endpoint in Section 1. No analytic atlas,
open-embedding theorem for global points, overlap map, or analytic
compactness assumption is smuggled into this transfer.

## 6. Exact types, named closures, warnings, and focused compiler evidence

The accepted audit logs contain the exact elaborated `#check` types,
hypotheses, and `#print axioms` results. Their exact target lists are in the
linked audit sources and are separately pinned, in order, by the new verifier:

- [SmoothAffinePresentationAudit: 3 targets](../RequestProject/Archimedean/SmoothAffinePresentationAudit.lean),
  [accepted exact types and closures](../verification/focused-runs/SmoothAffinePresentationAudit-20261006T030755.log).
- [ImplicitZeroSliceAudit: 18 targets](../RequestProject/Archimedean/ImplicitZeroSliceAudit.lean),
  [accepted exact types and closures](../verification/focused-runs/ImplicitZeroSliceAudit-20261006T030944.log).
- [PolynomialLocalChartAudit: 61 targets](../RequestProject/Archimedean/PolynomialLocalChartAudit.lean),
  [accepted exact types and closures](../verification/focused-runs/PolynomialLocalChartAudit-20261006T031408.log).
- [ComplexFibreLocalChartAudit: 2 targets](../RequestProject/Archimedean/ComplexFibreLocalChartAudit.lean),
  [accepted exact types and closures](../verification/focused-runs/ComplexFibreLocalChartAudit-20261006T031742.log):
  `complexFibre_exists_affinePoint_submersivePresentation` and
  `complexFibre_exists_affineLocalChart`. The final accepted log emits both
  complete declaration types and both standard-only closures.

Every one of the 84 accepted closures is confined to `propext`,
`Classical.choice`, and/or `Quot.sound`. The unchecked redundant
`ComplexFibreSmoothPresentationAudit` is excluded from the cohort. An
implementation's successful import is not substituted for its named audit.

The twelve accepted focused checks each have exit 0, byte-identical
canonical/run receipts, unchanged exact source and recursive local input
hashes, verified emitted artifacts, a successful guard, and a drained owned
process group:

| Module | Accepted focused receipt | Guard peak RSS (bytes) |
| --- | --- | ---: |
| SmoothAffinePresentation | [20261006T030459](../verification/focused-runs/SmoothAffinePresentation-20261006T030459.json) | 2,027,786,240 |
| SmoothAffinePointPresentation | [20261006T030615](../verification/focused-runs/SmoothAffinePointPresentation-20261006T030615.json) | 2,028,961,792 |
| ComplexFibreSmoothPresentation | [20261006T031034](../verification/focused-runs/ComplexFibreSmoothPresentation-20261006T031034.json) | 3,921,772,544 |
| PresentationComplement | [20261006T030652](../verification/focused-runs/PresentationComplement-20261006T030652.json) | 1,734,774,784 |
| ImplicitZeroSliceChart | [20261006T030813](../verification/focused-runs/ImplicitZeroSliceChart-20261006T030813.json) | 1,080,594,432 |
| PolynomialComplementImplicit | [20261006T031120](../verification/focused-runs/PolynomialComplementImplicit-20261006T031120.json) | 1,795,219,456 |
| PolynomialZeroLocusChart | [20261006T031321](../verification/focused-runs/PolynomialZeroLocusChart-20261006T031321.json) | 1,795,579,904 |
| ComplexFibreLocalChart | [20261006T031551](../verification/focused-runs/ComplexFibreLocalChart-20261006T031551.json) | 3,930,689,536 |
| SmoothAffinePresentationAudit | [20261006T030755](../verification/focused-runs/SmoothAffinePresentationAudit-20261006T030755.json) | 3,388,715,008 |
| ImplicitZeroSliceAudit | [20261006T030944](../verification/focused-runs/ImplicitZeroSliceAudit-20261006T030944.json) | 1,833,488,384 |
| PolynomialLocalChartAudit | [20261006T031408](../verification/focused-runs/PolynomialLocalChartAudit-20261006T031408.json) | 2,971,500,544 |
| ComplexFibreLocalChartAudit | [20261006T031742](../verification/focused-runs/ComplexFibreLocalChartAudit-20261006T031742.json) | 6,495,600,640 |

The first eleven used the unchanged ordinary profile: **4.5 GiB RSS**,
**8 GiB admission**, **3.25 GiB live reserve**, **180 seconds**, and **one
compiler**. Only the final exact two-target audit used the fresh 7 GiB RSS
allowance documented below; its admission, reserve, time, and concurrency
rules were unchanged. The guard's admission threshold is distinct from
its live reserve rule.

Accepted logs are not uniformly warning-free. `PresentationComplement`
has ten linter warnings: nine automatically included unused section-variable
warnings and one unused `simp` argument. `ImplicitZeroSliceChart` has one
no-op `change` tactic warning. `PolynomialComplementImplicit` has four:
two unused section-variable warnings and two unused `simp` arguments. The
other nine accepted logs have no warning messages. None of the accepted
logs reports an error, panic, or `sorry` warning. The full warnings remain
in the linked focused logs and their exact headers are retained by the
verifier in the eventual manifest.

## 7. Historical failures and the fresh consumed audit allowance

Failures are retained with their original logs, receipts, exact attempted
source hashes, nonzero exit codes, guards, and owned-group drains:

1. [ImplicitZeroSliceChart, 030721](../verification/focused-runs/ImplicitZeroSliceChart-20261006T030721.json)
   failed with two unknown `z0` identifiers. Its corrected source passed at
   030813. The failed source is not reclassified as accepted.
2. [PolynomialComplementImplicit, 030852](../verification/focused-runs/PolynomialComplementImplicit-20261006T030852.json)
   failed during elaboration, including the polynomial identity transport.
   Its corrected source passed at 031120.
3. [PolynomialZeroLocusChart, 031201](../verification/focused-runs/PolynomialZeroLocusChart-20261006T031201.json)
   encountered an unknown free variable and consequent elaboration errors;
   the guard stopped and drained that run. Its corrected source passed at
   031321.
4. [ComplexFibreLocalChartAudit, 031623](../verification/focused-runs/ComplexFibreLocalChartAudit-20261006T031623.json)
   hit the ordinary RSS ceiling during import traversal with zero log output:
   exit `-2`, peak **5,010,595,840 bytes**, minimum sampled available memory
   **8,621,600,768 bytes**. Its guard
   `.verification/guarded-hermitian-20261006T031623.json` confirms terminal
   owned-child status and an empty remaining group. This run established no
   named closure.

The final audit's exact unchanged source hash is
`2b32e4bf6bf972ef5b02ab18d5484f1ff0962dee5cc534e6600ecc202cc81707`.
The fresh approval in `.verification/LOCAL_CHART_AUDIT_7G_APPROVAL.json`
was issued at **03:17:15 UTC** for exactly this source and these two targets.
It allowed one attempt with a 7 GiB RSS ceiling, while preserving 8 GiB
admission, 3.25 GiB live reserve, 180 seconds, one compiler, existing locks,
and no parallel compiler or packing helpers. Its separate one-use marker
`.verification/LOCAL_CHART_AUDIT_7G_ONE_USE.json` was consumed at
**03:17:42.491670 UTC**. Its wrapper is
`.verification/run_local_chart_audit_7g_once.py`, SHA-256
`014a8ba1ce066212b6acbaa8ab97163c700055bb6e0d0e58b39d5339735e0834`.

The accepted guard
`.verification/guarded-local-chart-audit7g-20261006T031742.json` completed at
**03:18:02.574032 UTC**, exit 0, with peak RSS **6,495,600,640 bytes** and
minimum sampled available memory **8,307,286,016 bytes**. It reports no
error, stop signal, or remaining owned process. Both named standard-only
closures and both exact types were emitted. The observed run satisfied
the unchanged live-reserve rule and its source-specific RSS ceiling.

The earlier algebraic 6 GiB and affine-point 6/7 GiB allowances remain
consumed and hash-pinned; none authorized this run. The new allowance is
also consumed and permits no automatic retry or scope expansion. No
failed run has been reclassified as accepted.

## 8. External runtime qualification and fail-closed reconciliation

Paths beginning `.verification/` in this report name privately retained
restoration evidence, not public repository links. Public sources, logs,
and receipts use relative repository links. Raw review instructions and
private storage identifiers are omitted.

The actual-fibre modules depend on frozen S6 inputs outside the focused
runner's recursive local-source closure. The pinned external v2 manifest
`.verification/archimedean-external/AlgebraicFibres.external-imports.v2.json`
and read-only helper `verify_external_imports_v2.py` cover 18 external
sources, three configuration files, 198 artifact/sidecar entries, exact
symlink targets, compiler identity, and actual Lean package-prefix
resolution. Direct v2 pre/post captures currently bracket:

- `ComplexFibreSmoothPresentation-20261006T0310.{pre,post}.json`
- `ComplexFibreLocalChart-20261006T0315.{pre,post}.json`
- `ComplexFibreLocalChartAudit-20261006T0316.{pre,post}.json` (failed run)
- `ComplexFibreLocalChartAudit-20261006T0317.{pre,post}.json` (accepted run).

These records reside beside that helper. The accepted retry has its own
actual pre/post bracket; the failed attempt's bracket was not reused to
qualify it. A cwd-only unchanged-input assertion is not external runtime
qualification.

The new `.verification/verify_smooth_local_charts.py` performs only read-only
hash and receipt reconciliation and the pinned in-process external verifier.
It never starts Lean, Lake, or a subprocess. It pins all twelve intended
source hashes, the exact 3/18/61/2 named type-and-closure lists, the three
predecessor manifests, and all consumed predecessor allowance records. It
requires exact recursive local inputs, emitted artifact tuples, identical
canonical/run receipt bytes, success/drain guards, and each actual-fibre
accepted guard's matching runtime-v2 pre/post bracket. It rejects missing,
duplicate, nonstandard, or unexpected closures, absent or reordered exact
type output, and newly unpreserved failed attempts. Historical failure
records are hash-pinned separately. The sole exceptional guard requires the
fresh exact-source two-target approval, wrapper, and marker, prospective
approval/consumption timestamps, exactly one exceptional attempt, and the
preserved earlier ordinary failure. Prior allowances remain hash-pinned.

All checks must succeed before this verifier can write the sole new output
`verification/SMOOTH_AFFINE_LOCAL_CHARTS_2026-10-06.json`. Its `--check-only`
mode writes no files. The first read-only reconciliation correctly stopped
at the missing final canonical audit receipt; no premature completion
manifest was produced. After the final receipt and fresh exact-source
exception evidence arrived, read-only reconciliation passed all twelve
modules and 84 closures. The newly authorized manifest was then generated
and the read-only check repeated. Predecessor files are never rewritten.

Frozen predecessor manifests remain:

- Affine points, 8 modules:
  `84ec56956a56c0d69d21cab171e8db1e2f382b72c134a254f1aa8f821b1d1486`
- Literal charts, 13 modules:
  `0299f45aef050e2f6aaf2f68aafe8fd666edd8da7ce3c38d7719f6494f5d5e5d`
- Finite Hermitian, 19 modules:
  `98f4b4e598826bdeddf8766026183e8f1be29968edaa88947f725d1ec97e3f28`

Their accepted sources and artifacts are also checked unchanged. The
ordinary wrapper remains SHA-256
`847e4bdb7a1aacfb6f63ff52315295d60cd989791b3fb2a3018d4a1ff3ecc0dd`.

## 9. Remaining obligations and downstream scope

The new implementation discharges the affine-local submersive-presentation
and dimension-one implicit-chart construction under the explicit smoothness
hypothesis, and its final named endpoint audit is now accepted as above.

The following are separate, unproved obligations here:

1. Compatibility of section-evaluation topologies under affine restriction
   and overlap; analytic open-embedding results for those inclusions; a
   global topology on actual complex-rational points.
2. Compatible transition maps and a global analytic atlas, followed by the
   analytification/properness comparison required for analytic compactness.
3. Actual coefficient-line, metric, and conjugation gluing, then global
   literal Dolbeault forms, complementary currents, continuous integration
   pairing, and the prescribed Stokes/transpose statement.
4. Geometric adjoint/Laplacian, continuous harmonic reduction and closed
   range, integral and trace comparison, cutoffs of that same differential,
   regularization, and the conventional Quillen comparison.

The previously checked finite Hermitian determinant transport remains a
finite-dimensional foundation. This checkpoint supplies an additional local
geometric prerequisite, not geometric analytic torsion or a global
Dolbeault/current complex. It introduces no supplied torsion scalar and
changes neither thetaH0/thetaH1/thetaH2 nor S6, finite-model, codifferent,
CUBE/MUM, or coefficient-pullback constructions.
