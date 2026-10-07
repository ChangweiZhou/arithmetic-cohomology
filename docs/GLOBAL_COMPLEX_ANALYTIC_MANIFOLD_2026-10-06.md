# Full global chart transitions and the actual complex analytic manifold

2026-10-06 UTC. Branch `iteration-11-sparkie-internal-dolbeault-determinant`.
Published predecessor `2e9fc531a76c5bb38f9a2292393d2574ac72da5c`, tree
`1894eff8979b71d361f7c4f91ad6b8866d319989`, after checked S6
`e1af08190c8834e0d0b8c28a7532f9c060ae628b`.

## Acceptance status: complete bounded three-module checkpoint

**Both implementation modules and the plain audit passed, with 15 checked
declaration-type displays and 15 named standard-only axiom closures.**
The transition and manifold implementations passed the ordinary resource
profile. The 15-target audit passed under a fresh prospective exact-source
one-use 7 GiB allowance, peaking at 6,525,542,400 bytes. It had no concrete
error or interruption; its owned process group drained at
06:41:38.366326 UTC. That allowance is consumed and authorizes no retry.

The earlier source-elaboration failure and ordinary audit RSS stop remain
failed attempts with their original evidence. The final read-only
reconciliation checks the exact three accepted source/input/artifact tuples,
two failure tuples, all five external runtime-v2 before/after brackets, the
ordered type and closure inventories, and all six frozen predecessor
manifests and their accepted sources, recursive inputs, artifacts, and evidence.
No full-repository build is claimed.

The compiled manifold endpoint is

    hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)
    letI := complexRationalPointTopology C σ
    letI := complexFibreChartedSpace C σ hSmooth
    IsManifold (modelWithCornersSelf ℂ ℂ) ω (ComplexRationalPoint C σ).

The topology, carrier, selected charts, and atlas are the existing constructed
ones. No additional compatibility or manifold hypothesis is assumed.

## 1. Constructed full-overlap transition adapter

[`ComplexFibreGlobalTransitions`](../RequestProject/Archimedean/ComplexFibreGlobalTransitions.lean)
proves that restriction preserves the literal global point. For the fixed
chosen global charts at `p` and `q`, the actual global inverse agrees with
the restricted inverse followed by inclusion, on the actual restricted target. Given an actual common
restriction with open embeddings, its transition source lies in the source
of the full global transition, and the two maps agree on the restricted first
target. These restriction helpers expose their explicit open-embedding
hypotheses; the geometric full-overlap theorem constructs those embeddings
from genuine common principal opens.

For each `z ∈ T.source`, where `T` is the full fixed chart transition, the
existence theorem supplies actual `W`, inclusions into the two fixed affine
opens, genuine sections `a`, `b` with

    W = (complexFibre C σ).basicOpen a
    W = (complexFibre C σ).basicOpen b,

and an actual point `r` over `W`. If `d₀`, `d₁` are the literal restricted
charts and `G := d₀.symm.trans d₁`, the conclusion retains

    d₀ r = z ∧ r ∈ d₀.source ∧ r ∈ d₁.source ∧
    z ∈ G.source ∧ IsOpen G.source ∧ G.source ⊆ T.source ∧
    Set.EqOn G T G.source ∧ AnalyticOnNhd ℂ G G.source ∧
    AnalyticOnNhd ℂ G.symm G.target.

The open neighborhood and equality transfer the analytic germ to the actual
fixed global transition at every full-overlap point. This proves
`AnalyticOnNhd ℂ T T.source`. Exchanging the same fixed charts proves
`AnalyticOnNhd ℂ T.symm T.target`, and a final theorem retains both statements
together. The charts are not reselected in this construction.

[`ComplexFibreIsManifold`](../RequestProject/Archimedean/ComplexFibreIsManifold.lean)
uses precisely these full-overlap statements for the chosen-range atlas and
establishes complex analytic regularity `ω`. The proof extracts both chart
centers from the exact range description of the existing atlas and applies
the proved analytic transitions. The topology and charted-space structure are
installed with the same explicit `letI` values as in the predecessor. Its
exact type and named standard-only axiom closure are checked by the plain audit.

## 2. Exact checked declarations and compiler evidence

The accepted files are

- `RequestProject/Archimedean/ComplexFibreGlobalTransitions.lean`;
- `RequestProject/Archimedean/ComplexFibreIsManifold.lean`;
- `RequestProject/Archimedean/ComplexFibreGlobalAnalyticAudit.lean`.

The audit's `#check` and `#print axioms` target lists are separately frozen at
15 targets each, with the same ordered declaration names listed below. All
15 type displays and all 15 closures occur in the accepted audit log, in that order.
Logs contain checked pretty-printed declaration types and may contain `⋯`;
the pinned implementation sources provide the exact unabridged declarations,
binders, hypotheses, and proofs. Each named closure in this audit contains
exactly `propext`, `Classical.choice`, and `Quot.sound`. Lean displays the
analytic order `ω` as `⊤` in the endpoint type; the source specifies `ω`.

Each accepted tuple includes the exact source and recursive local inputs,
artifact hashes, canonical and timestamped receipts, log, resource guard,
and drained owned process group. Every actual-fibre consumer, including every
failed attempt, has matching external runtime-v2 qualification captures
before and after its exact guard. These captures include the actual package
prefix resolution, exact runtime artifacts, and consumer artifact symlinks.
All failed attempts remain failures with their original evidence.

The new verifier is `.verification/verify_global_analytic_manifold.py`.
Its default mode and `--check-only` are read-only. Every source, evidence,
report, and predecessor tuple is fixed, and missing or changed evidence fails
closed. `--write-manifest` exclusively creates the new completion manifest
after all exact checks pass; it never rewrites a predecessor manifest.

### Exact ordered type and named-closure inventories

- `ArithCoh.Archimedean.complexRationalPointTopology`
- `ArithCoh.Archimedean.complexFibreGlobalChartAt`
- `ArithCoh.Archimedean.complexFibreGlobalChartAt_symm`
- `ArithCoh.Archimedean.complexFibreGlobalChartAt_apply`
- `ArithCoh.Archimedean.complexFibreChartedSpace`
- `ArithCoh.Archimedean.complexFibreChartedSpace_atlas`
- `ArithCoh.Archimedean.ComplexFibreAffinePoint.toComplexRationalPoint_mapOfLE`
- `ArithCoh.Archimedean.complexFibreGlobalChartAt_restrictChart_symm`
- `ArithCoh.Archimedean.complexFibreGlobalChartAt_restrictTransition_source_subset`
- `ArithCoh.Archimedean.complexFibreGlobalChartAt_restrictTransition_eqOn`
- `ArithCoh.Archimedean.complexFibreGlobalChartAt_transition_exists_commonPrincipal`
- `ArithCoh.Archimedean.complexFibreGlobalChartAt_transition_analyticOnNhd`
- `ArithCoh.Archimedean.complexFibreGlobalChartAt_transition_symm_analyticOnNhd`
- `ArithCoh.Archimedean.complexFibreGlobalChartAt_transition_analyticOnNhd_both`
- `ArithCoh.Archimedean.complexFibre_isManifold`

### Preserved failed attempts

The first ordinary `ComplexFibreGlobalTransitions` attempt at 06:36:49 UTC
failed during source elaboration, starting with the instance-synthesis error
at line 93. Its peak RSS was 3,890,323,456 bytes, its owned process group
drained, and its exact failed guard, receipt, log, and matching external-v2
bracket are retained. The repaired source passed the separate 06:38:26
ordinary attempt. The first failure is not reclassified as acceptance.
Uncompiled source revisions are not compiler attempts.

The ordinary `ComplexFibreGlobalAnalyticAudit` attempt at 06:39:24 UTC stopped
during import loading at an observed peak RSS of 4,837,904,384 bytes, above
the ordinary 4,831,838,208-byte ceiling. It produced an empty log and no
declaration-type or closure output, reported no concrete Lean error, and its
owned process group drained. Its original failed receipt, guard, log, and
external-v2 bracket are preserved as a separate failure.

### Accepted transition implementation evidence

The source SHA-256 is
`a7abda7f8d9fff81fc0e0c15b3199484387f72b6424918f3ff8ad90560ecf548`.
The [06:38:26 run receipt](../verification/focused-runs/ComplexFibreGlobalTransitions-20261006T063826.json),
[canonical receipt](../verification/focused-runs/receipts/RequestProject.Archimedean.ComplexFibreGlobalTransitions.json),
and [log](../verification/focused-runs/ComplexFibreGlobalTransitions-20261006T063826.log)
record successful compilation with unchanged source and recursive inputs.
Peak RSS was 3,917,479,936 bytes. The owned process group drained, and
matching external runtime-v2 captures bracket the actual guard. The exact
artifact tuple and its named axiom closures are pinned by the verifier.

### Accepted manifold implementation evidence

The source SHA-256 is
`360672ea627f8cd358e314b7a212c7c48c088927e1cf5585f1d9aa2c0b8518e4`.
The [06:38:55 run receipt](../verification/focused-runs/ComplexFibreIsManifold-20261006T063855.json),
[canonical receipt](../verification/focused-runs/receipts/RequestProject.Archimedean.ComplexFibreIsManifold.json),
and [log](../verification/focused-runs/ComplexFibreIsManifold-20261006T063855.log)
record successful compilation with unchanged source and recursive inputs.
Peak RSS was 3,906,310,144 bytes. The owned process group drained, and
matching external runtime-v2 captures bracket its actual guard.

### Accepted plain audit evidence

The source SHA-256 is
`34d5a2f39f02e6e47445f2eb847b66b17d9a88b56f67a6b191981f91cdb5152a`.
The [06:40:48 run receipt](../verification/focused-runs/ComplexFibreGlobalAnalyticAudit-20261006T064048.json),
[canonical receipt](../verification/focused-runs/receipts/RequestProject.Archimedean.ComplexFibreGlobalAnalyticAudit.json),
and [checked type and closure log](../verification/focused-runs/ComplexFibreGlobalAnalyticAudit-20261006T064048.log)
record successful compilation with unchanged source and recursive inputs.
This plain audit has no `module` header and separately checks the exact
ordered 15 types and 15 named closures. Its `.olean` and `.ilean` artifacts,
restricted one-use guard, and external runtime-v2 bracket are pinned.

## 3. Resource and predecessor preservation

The ordinary profile is one compiler, a 4,831,838,208-byte RSS ceiling,
8,589,934,592-byte admission threshold, 3,489,660,928-byte live reserve,
and 180-second limit. A fresh prospective allowance authorized at 06:40:13 UTC
covers exactly one 15-target audit of source SHA-256
`34d5a2f39f02e6e47445f2eb847b66b17d9a88b56f67a6b191981f91cdb5152a`
with a 7,516,192,768-byte ceiling. It keeps the ordinary admission threshold,
live reserve, 180-second limit, and single compiler unchanged. Its restricted
wrapper consumed the one-use marker before the attempt; no retry or other
compiler or packing helper was authorized. The audit passed; the allowance
is now consumed and permits no further attempt.
All earlier allowances, including the preceding chart-cover audit allowance,
are consumed and authorize no additional attempt.

All six earlier manifests remain frozen: the finite Hermitian determinant,
literal affine chart, affine complex points, smooth affine local charts,
principal-open transitions, and global complex point-cover checkpoints.
The latest manifest is
`verification/GLOBAL_COMPLEX_POINT_COVER_2026-10-06.json`, SHA-256
`6c5f50cce216ea36d8dd4bcd1aa0a73ad84dd441563ec348d2663c90fe587eda`.
Their accepted sources, recursive inputs, artifacts, receipts, logs, guards,
and embedded pinned evidence were rechecked unchanged.

Preservation remaining at the preceding accepted handoff is 3,481,600 bytes
within the existing 37,748,736-byte combined allocation. This report makes
no new allocation or archive/publication claim. Subsequent bounded checkpoint
preservation and publication have separate evidence.
No full-repository build has been run for this cohort.

## 4. Boundary of this checkpoint

The proved full-overlap analytic compatibility and `IsManifold` do not
establish Hausdorffness, second countability, analytic compactness,
coefficient-line or metric gluing, or literal global forms and currents.
The Dolbeault/current differential and integration transpose, harmonic and
integral comparison, geometric spectral cutoffs, regularization, analytic
torsion, and Quillen comparison remain downstream. The already-proved finite
Hermitian determinant transport remains a distinct finite-dimensional result.
