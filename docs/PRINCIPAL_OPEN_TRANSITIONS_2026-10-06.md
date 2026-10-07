# Principal-open points and local affine-chart transitions

2026-10-06 UTC. Branch `iteration-11-sparkie-internal-dolbeault-determinant`.
Published predecessor `d07fc6de297a4b35a4634335bc4e1eb1ccff7a80`, tree
`e74e51e3bfbaeb53226ad924a00dac3204e0fff8`, after checked S6
`e1af08190c8834e0d0b8c28a7532f9c060ae628b`. Main remains outside this checkpoint.

## Acceptance status: complete bounded eighteen-module checkpoint

**All eighteen modules are accepted: twelve implementations and six named
audits, with 59 standard-only closures (15 + 9 + 8 + 4 + 21 + 2).**
Seventeen modules passed under the ordinary resource profile. The final
consolidated two-target actual-fibre audit passed under a fresh, prospectively
approved, exact-source one-use 7 GiB allowance. Its accepted peak RSS was
6,507,495,424 bytes, within the 7,516,192,768-byte ceiling. Its owned process
group fully drained at 05:30:13.437817 UTC.

The ordinary audit attempt had stopped during import loading at an observed
4,886,130,688 bytes, before emitting any declaration type or closure. Its log
was empty, with no concrete source-elaboration error, and its owned process
group drained cleanly. That failed attempt and four source-elaboration failures
remain failures with their original evidence. The new allowance is now
consumed. All predecessor allowances remain consumed and unchanged.

Full fail-closed reconciliation passed for all eighteen exact source, recursive
local input, artifact, receipt and guard tuples, all 59 named closures, the
current external runtime-v2 qualification, and matching pinned pre/post
brackets. The [new completion manifest](../verification/PRINCIPAL_OPEN_TRANSITIONS_2026-10-06.json)
records the complete evidence. The unchecked redundant
`ComplexFibreRegularChartAudit` remains excluded. The regular-chart witness
and compatibility endpoint are the two explicit targets of
`ComplexFibreChartCompatibilityAudit`.

This checkpoint concerns local analytic geometry needed before the literal
Dolbeault/current construction. It does not construct that complex, harmonic
reduction, integral comparison, geometric spectral cutoffs, regularization,
geometric analytic torsion, or a Quillen comparison. The previously completed
finite Hermitian determinant mechanism remains a separate frozen predecessor.
No full-repository build, publication, backup or restoration is asserted here.

## 1. Forward coordinates and actual same-affine transitions

[`AffineChartCoordinate`](../RequestProject/Archimedean/AffineChartCoordinate.lean)
constructs the free coordinate from the actual one-dimensional submersive
presentation. `presentationLineCoordinateIndex` is the inverse image of
`0 : Fin 1` under the accepted complement equivalence;
`presentationLineCoordinateSection P h` is the corresponding generator
`P.val` in the actual algebra. For an actual `P`, center `x`, dimension
identity `h : P.dimension = 1`, and any algebra point `q`, the proved formula is

    presentationAffinePointLineChart P x h q =
      q (presentationLineCoordinateSection P h) -
        x (presentationLineCoordinateSection P h).

It is a globally valid formula for the forward map, not a chart-property
field supplied to a structure. All finite index and scalar-algebra hypotheses
are retained in the pinned source and checked declaration output.

[`AffineChartTransitions`](../RequestProject/Archimedean/AffineChartTransitions.lean)
allows independent presentations `P`, `Q` and independent centers `x`, `y`
of the same complex algebra. Write `eP` and `eQ` for their constructed line
charts. The transition is literally `eP.symm.trans eQ`, an actual
`OpenPartialHomeomorph ℂ ℂ`, with

    source = eP.target ∩ eP.symm ⁻¹' eQ.source
    target = eQ.target ∩ eQ.symm ⁻¹' eP.source.

Both sets are open by the open-partial-homeomorphism construction. The
coordinate expression is analytic throughout `eP.target`, using the
already-proved inverse evaluation of Q's actual coordinate section and
subtraction of its center value. Restricting that theorem proves analyticity
on the true transition source. Swapping the charts is exactly the inverse
transition and proves analyticity on the true target. No analytic structure
on the affine-point wrapper is assumed.

## 2. Geometric inclusion, the same scalar map, and evaluation naturality

[`AffinePointRestriction`](../RequestProject/Archimedean/AffinePointRestriction.lean)
works for an actual scheme `X`, morphism `f : X ⟶ Spec (CommRingCat.of ℂ)`,
and inclusion `i : V ≤ U`. Its section restriction is precisely
`X.presheaf.map (homOfLE i).op`. The scalar maps induced by the same `f` satisfy

    affineSectionScalarMap f U ≫ affineSectionRestriction i =
      affineSectionScalarMap f V.

`AffineSchemePoint.mapOfLE f i` is genuine scheme-morphism composition with
`X.homOfLE i`. It is injective, retains the same point after composition with
`U.ι`, and is continuous for the existing section-evaluation topologies.
The actual naturality identity is

    sectionEvaluation f (mapOfLE f i q) a =
      sectionEvaluation f q (affineSectionRestriction i a).

For every section `s`, `sectionEvaluation_ne_zero_iff_mem_basicOpen` identifies
nonzero complex evaluation with membership of the genuine global scheme point
`(p.1 ≫ U.ι) default` in `X.basicOpen s`. This statement does not require
an affine ambient open.

## 3. Literal principal points, empty loci, and localization fractions

[`PrincipalAffinePointEquiv`](../RequestProject/Archimedean/PrincipalAffinePointEquiv.lean)
constructs the geometric point equivalence

    basicOpenPointEquiv (f : X ⟶ Spec (CommRingCat.of ℂ)) (s : Γ(X,U)) :
      AffineSchemePoint f (X.basicOpen s) ≃
        {p : AffineSchemePoint f U // sectionEvaluation f p s ≠ 0}.

Its forward map is the actual point inclusion. Surjectivity uses genuine
factorization through the open immersion; injectivity uses its monomorphism.
Neither a nonempty point space nor a total lift off the nonvanishing locus is
assumed. The equivalence therefore includes empty loci.

For `hU : IsAffineOpen U`, every actual section `b : Γ(X,X.basicOpen s)`
has an actual localization fraction with the actual restriction map:

    ∃ (n : ℕ) (a : Γ(X,U)),
      b * (affineSectionRestriction (X.basicOpen_le s) s)^n =
        affineSectionRestriction (X.basicOpen_le s) a.

The proof uses `hU.isLocalization_basicOpen s` and
`IsLocalization.Away.surj s b`. At an actual principal point `q`, evaluation
of this equality gives

    sectionEvaluation f q b =
      sectionEvaluation f (mapOfLE f (X.basicOpen_le s) q) a /
        sectionEvaluation f (mapOfLE f (X.basicOpen_le s) q) s ^ n.

The denominator is proved nonzero because the point lies in the genuine
principal open. The fraction identity is not assumed as an analytic formula.

[`PrincipalAffinePoints`](../RequestProject/Archimedean/PrincipalAffinePoints.lean)
upgrades the equivalence, for `hU`, to the actual homeomorphism

    principalOpenPointHomeomorph f hU s :
      AffineSchemePoint f (X.basicOpen s) ≃ₜ
        {p : AffineSchemePoint f U // sectionEvaluation f p s ≠ 0}.

Inverse continuity follows by testing each section evaluation and using the
literal fraction formula with a nonvanishing denominator. The literal
nonvanishing locus is open in the complex evaluation topology, so
`isOpenEmbedding_mapOfLE_basicOpen f hU s` proves
`IsOpenEmbedding (mapOfLE f (X.basicOpen_le s))` for the actual inclusion.
This is stronger than an assertion of Zariski openness. Empty loci still
require no invented point.

## 4. Restricted charts and analyticity on the whole true target

[`AffineSchemeChartRestriction`](../RequestProject/Archimedean/AffineSchemeChartRestriction.lean)
defines `restrictChart f i hi q0 e` by composition of the actual inclusion's
open partial homeomorphism with `e`. Here `hi` explicitly proves the inclusion
an open embedding, and `q0 : AffineSchemePoint f V` is a genuine point of the
smaller open. That point supplies the `Nonempty` instance needed for a total
inverse away from its valid target; no inverse law is claimed away from the
target. On the genuine target, the theorem proves

    mapOfLE f i ((restrictChart f i hi q0 e).symm z) = e.symm z.

A forward regular coordinate restricts by the actual structure-sheaf map.
The generic `analyticOnNhd_chartTransition` and its two-direction version
remain explicitly conditional on forward regular-coordinate identities and
analytic inverse evaluation of all sections. Their hypotheses are not
misreported as constructed geometry.

[`PrincipalChartAnalytic`](../RequestProject/Archimedean/PrincipalChartAnalytic.lean)
discharges the open-embedding condition for principal opens. Given an ambient
chart with analytic inverse section evaluations, it proves every inverse
evaluation on the **whole genuine restricted target** analytic. For a section
of the smaller open it obtains a localization fraction, identifies the
restricted inverse after the actual inclusion, and proves the denominator
nonzero everywhere on that target. The quotient is analytic there, and
`AnalyticOnNhd.congr` uses the openness of the target to transfer the formula.
The `principalRestrictChart` endpoint has no residual open-embedding premise;
the original chart's inverse-evaluation hypothesis remains explicit.

The topological principal-point homeomorphism covers empty spaces. A
restricted chart's total inverse separately requires the genuine `q0`.
The common-point endpoint below constructs precisely the point it needs.

## 5. Independent affine charts and a common principal refinement

[`CommonPrincipalChartTransition`](../RequestProject/Archimedean/CommonPrincipalChartTransition.lean)
accepts arbitrary affine opens `U`, `V` and independent chart witnesses
`eU`, `eV`, with explicit regular-coordinate and inverse-evaluation hypotheses.
A common genuine point is supplied as `pU`, `pV` satisfying

    pU.1 ≫ U.ι = pV.1 ≫ V.ι,
    pU ∈ eU.source,  pV ∈ eV.source.

`exists_commonPrincipal_chartTransition` uses the scheme theorem
`exists_basicOpen_le_affine_inter` to construct an open `W`, inclusions
`iU : W ≤ U`, `iV : W ≤ V`, actual sections `a`, `b`, and equations

    W = X.basicOpen a,  W = X.basicOpen b.

It constructs a genuine `q : AffineSchemePoint f W`, and proves both identities

    mapOfLE f iU q = pU,  mapOfLE f iV q = pV.

The principal-point open-embedding theorems give the actual restricted charts
`dU`, `dV`. The endpoint retains all of the following conclusions:

    q ∈ dU.source ∧ q ∈ dV.source ∧
    dU q ∈ (dU.symm.trans dV).source ∧
    (dU.symm.trans dV) (dU q) = dV q ∧
    AnalyticOnNhd ℂ (dU.symm.trans dV) (dU.symm.trans dV).source ∧
    AnalyticOnNhd ℂ (dU.symm.trans dV).symm (dU.symm.trans dV).target.

Thus this transition has a genuine common-point anchor and a nonempty open
source at that point; it is not an empty-domain compatibility claim. Both
analytic directions follow from actual section restriction and localization.
The domain is the transition domain of these restricted charts on `W`.
No identification with the entire global overlap is claimed.

## 6. Discharging the generic analytic hypotheses

[`AffineSchemePresentationChart`](../RequestProject/Archimedean/AffineSchemePresentationChart.lean)
fixes the section algebra to `affineSectionAlgebra f U`, derived from the
same geometric `f`. `AffineSectionSubmersivePresentation f U ι ρ` is an
actual algebraic submersive presentation of that algebra. Its dimension
binder retains the same scalar instance explicitly:

    h : letI := affineSectionAlgebra f U; P.dimension = 1.

It constructs
`affineSchemePresentationLineChart f hU P q0 h`, proves its center belongs
to its source and maps to zero, derives its actual section coordinate, and
proves inverse evaluation of every actual section analytic throughout its
target. These analytic properties are outputs of the construction.

[`AffineSchemePresentationTransitions`](../RequestProject/Archimedean/AffineSchemePresentationTransitions.lean)
allows arbitrary independent affine opens, presentations, and chart centers.
Its `exists_commonPrincipal_presentationChartTransition` specializes the
generic theorem to the constructed charts and discharges **all** of the
regular-coordinate and inverse-evaluation hypotheses. Its remaining inputs
are the actual algebraic presentations with dimension one, affine opens,
centers, and the genuine common source point and its inclusion equality.

[`ComplexFibreRegularChart`](../RequestProject/Archimedean/ComplexFibreRegularChart.lean)
strengthens the frozen local-chart endpoint by retaining the derived forward
regular section. For `K` a number field, `C : ProjectiveFlatRelativeCurve K`,
`σ : K →+* ℂ`, and

    hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C),

`complexFibre_exists_affineRegularChart C σ hSmooth p` constructs an affine
`U`, its actual lift `q` of the prescribed `ComplexRationalPoint C σ`, a
chart `e` centered at zero, and `s : Γ(complexFibre C σ,U)`, such that

    ∀ r, e r = sectionEvaluation (complexFibreMap C σ) r s -
      sectionEvaluation (complexFibreMap C σ) q s,

and every inverse section evaluation is analytic on `e.target`.
The actual scalar map, actual `complexFibreMap`, and the explicit smooth
relative-dimension-one hypothesis remain visible. Smoothness is not inferred
from S6 LCI, properness or flatness.

[`ComplexFibreChartCompatibility`](../RequestProject/Archimedean/ComplexFibreChartCompatibility.lean)
proves `complexFibre_exists_pair_affineRegularCharts_compatible` under the
same exact `hSmooth`. Two independently prescribed fibre points `r₀`, `r₁`
receive independently constructed affine regular charts. For every genuine
common point of their sources, the theorem supplies the common principal
refinement, both point-map identities, the common-point coordinate anchor,
and both analytic transition directions. It obtains the regular-coordinate
and inverse-evaluation facts from `complexFibre_exists_affineRegularChart`;
no conclusion-shaped compatibility field or unproved analytic premise is
accepted at the fibre endpoint. The exact unabridged theorem statement is
in the pinned source. The named actual-fibre audit log below records its
successful checked, pretty-printed declaration output and named axiom closure;
the pretty-printer abbreviates part of the long final type with `⋯`.

## 7. Exact focused compilation and named audit evidence

Every row below has a successful focused receipt and passes the complete
pinned reconciliation. The successful checked declaration-output and named
closure logs are part of that reconciliation.

| Module | Current focused evidence | Named closures |
|---|---|---:|
| [`AffineChartCoordinate`](../RequestProject/Archimedean/AffineChartCoordinate.lean) | [accepted log](../verification/focused-runs/AffineChartCoordinate-20261006T050536.log) · [receipt](../verification/focused-runs/receipts/RequestProject.Archimedean.AffineChartCoordinate.json) | — |
| [`AffineChartTransitions`](../RequestProject/Archimedean/AffineChartTransitions.lean) | [accepted log](../verification/focused-runs/AffineChartTransitions-20261006T050715.log) · [receipt](../verification/focused-runs/receipts/RequestProject.Archimedean.AffineChartTransitions.json) | — |
| [`ComplexFibreRegularChart`](../RequestProject/Archimedean/ComplexFibreRegularChart.lean) | [accepted log](../verification/focused-runs/ComplexFibreRegularChart-20261006T052158.log) · [receipt](../verification/focused-runs/receipts/RequestProject.Archimedean.ComplexFibreRegularChart.json) | — |
| [`AffinePointRestriction`](../RequestProject/Archimedean/AffinePointRestriction.lean) | [accepted log](../verification/focused-runs/AffinePointRestriction-20261006T050624.log) · [receipt](../verification/focused-runs/receipts/RequestProject.Archimedean.AffinePointRestriction.json) | — |
| [`PrincipalAffinePointEquiv`](../RequestProject/Archimedean/PrincipalAffinePointEquiv.lean) | [accepted log](../verification/focused-runs/PrincipalAffinePointEquiv-20261006T050911.log) · [receipt](../verification/focused-runs/receipts/RequestProject.Archimedean.PrincipalAffinePointEquiv.json) | — |
| [`PrincipalAffinePoints`](../RequestProject/Archimedean/PrincipalAffinePoints.lean) | [accepted log](../verification/focused-runs/PrincipalAffinePoints-20261006T051415.log) · [receipt](../verification/focused-runs/receipts/RequestProject.Archimedean.PrincipalAffinePoints.json) | — |
| [`AffineSchemeChartRestriction`](../RequestProject/Archimedean/AffineSchemeChartRestriction.lean) | [accepted log](../verification/focused-runs/AffineSchemeChartRestriction-20261006T051447.log) · [receipt](../verification/focused-runs/receipts/RequestProject.Archimedean.AffineSchemeChartRestriction.json) | — |
| [`PrincipalChartAnalytic`](../RequestProject/Archimedean/PrincipalChartAnalytic.lean) | [accepted log](../verification/focused-runs/PrincipalChartAnalytic-20261006T051609.log) · [receipt](../verification/focused-runs/receipts/RequestProject.Archimedean.PrincipalChartAnalytic.json) | — |
| [`CommonPrincipalChartTransition`](../RequestProject/Archimedean/CommonPrincipalChartTransition.lean) | [accepted log](../verification/focused-runs/CommonPrincipalChartTransition-20261006T051827.log) · [receipt](../verification/focused-runs/receipts/RequestProject.Archimedean.CommonPrincipalChartTransition.json) | — |
| [`AffineSchemePresentationChart`](../RequestProject/Archimedean/AffineSchemePresentationChart.lean) | [accepted log](../verification/focused-runs/AffineSchemePresentationChart-20261006T052253.log) · [receipt](../verification/focused-runs/receipts/RequestProject.Archimedean.AffineSchemePresentationChart.json) | — |
| [`AffineSchemePresentationTransitions`](../RequestProject/Archimedean/AffineSchemePresentationTransitions.lean) | [accepted log](../verification/focused-runs/AffineSchemePresentationTransitions-20261006T052351.log) · [receipt](../verification/focused-runs/receipts/RequestProject.Archimedean.AffineSchemePresentationTransitions.json) | — |
| [`ComplexFibreChartCompatibility`](../RequestProject/Archimedean/ComplexFibreChartCompatibility.lean) | [accepted log](../verification/focused-runs/ComplexFibreChartCompatibility-20261006T052649.log) · [receipt](../verification/focused-runs/receipts/RequestProject.Archimedean.ComplexFibreChartCompatibility.json) | — |
| [`AffineChartTransitionsAudit`](../RequestProject/Archimedean/AffineChartTransitionsAudit.lean) | [accepted log](../verification/focused-runs/AffineChartTransitionsAudit-20261006T051256.log) · [receipt](../verification/focused-runs/receipts/RequestProject.Archimedean.AffineChartTransitionsAudit.json) | 15 |
| [`AffinePointRestrictionAudit`](../RequestProject/Archimedean/AffinePointRestrictionAudit.lean) | [accepted log](../verification/focused-runs/AffinePointRestrictionAudit-20261006T050820.log) · [receipt](../verification/focused-runs/receipts/RequestProject.Archimedean.AffinePointRestrictionAudit.json) | 9 |
| [`PrincipalAffinePointEquivAudit`](../RequestProject/Archimedean/PrincipalAffinePointEquivAudit.lean) | [accepted log](../verification/focused-runs/PrincipalAffinePointEquivAudit-20261006T051112.log) · [receipt](../verification/focused-runs/receipts/RequestProject.Archimedean.PrincipalAffinePointEquivAudit.json) | 8 |
| [`PrincipalAffinePointsAudit`](../RequestProject/Archimedean/PrincipalAffinePointsAudit.lean) | [accepted log](../verification/focused-runs/PrincipalAffinePointsAudit-20261006T051709.log) · [receipt](../verification/focused-runs/receipts/RequestProject.Archimedean.PrincipalAffinePointsAudit.json) | 4 |
| [`CommonPrincipalChartTransitionAudit`](../RequestProject/Archimedean/CommonPrincipalChartTransitionAudit.lean) | [accepted log](../verification/focused-runs/CommonPrincipalChartTransitionAudit-20261006T052458.log) · [receipt](../verification/focused-runs/receipts/RequestProject.Archimedean.CommonPrincipalChartTransitionAudit.json) | 21 |
| [`ComplexFibreChartCompatibilityAudit`](../RequestProject/Archimedean/ComplexFibreChartCompatibilityAudit.lean) | [accepted log](../verification/focused-runs/ComplexFibreChartCompatibilityAudit-20261006T052953.log) · [receipt](../verification/focused-runs/receipts/RequestProject.Archimedean.ComplexFibreChartCompatibilityAudit.json) | 2 |

Each audit contains the exact matching `#check @…` and `#print axioms …`
cohorts. Accepted audit logs contain successful checked, pretty-printed
declaration output in the same order and named axiom closures. Pretty-printed
output may contain `⋯`; the exact unabridged theorem statements and definitions
are in the pinned Lean sources. Each named closure uses only `propext`,
`Classical.choice`, and `Quot.sound` (or a subset). Missing, duplicate,
unexpected or nonstandard closures are hard failures. The complete accepted cohort
is listed explicitly here.

### AffineChartTransitionsAudit: 15 exact named targets

- `ArithCoh.Archimedean.presentationLineCoordinateIndex`
- `ArithCoh.Archimedean.presentationComplementLine_apply`
- `ArithCoh.Archimedean.presentationLineCoordinateSection`
- `ArithCoh.Archimedean.presentationAffinePointChart_apply`
- `ArithCoh.Archimedean.presentationAffinePointLineChart_apply`
- `ArithCoh.Archimedean.presentationAffinePointLineTransition`
- `ArithCoh.Archimedean.presentationAffinePointLineTransition_source`
- `ArithCoh.Archimedean.presentationAffinePointLineTransition_target`
- `ArithCoh.Archimedean.isOpen_presentationAffinePointLineTransition_source`
- `ArithCoh.Archimedean.isOpen_presentationAffinePointLineTransition_target`
- `ArithCoh.Archimedean.presentationAffinePointLineTransition_apply`
- `ArithCoh.Archimedean.presentationAffinePointLineTransition_symm`
- `ArithCoh.Archimedean.analyticOnNhd_presentationAffinePointLineChart_changeCoordinates`
- `ArithCoh.Archimedean.analyticOnNhd_presentationAffinePointLineTransition`
- `ArithCoh.Archimedean.analyticOnNhd_presentationAffinePointLineTransition_symm`

### AffinePointRestrictionAudit: 9 exact named targets

- `ArithCoh.Archimedean.affineSectionRestriction`
- `ArithCoh.Archimedean.affineSectionScalarMap_restrict`
- `ArithCoh.Archimedean.affineSectionRestriction_topIso_inv`
- `ArithCoh.Archimedean.AffineSchemePoint.mapOfLE`
- `ArithCoh.Archimedean.AffineSchemePoint.mapOfLE_comp_ι`
- `ArithCoh.Archimedean.AffineSchemePoint.mapOfLE_injective`
- `ArithCoh.Archimedean.AffineSchemePoint.sectionEvaluation_mapOfLE`
- `ArithCoh.Archimedean.AffineSchemePoint.continuous_mapOfLE`
- `ArithCoh.Archimedean.AffineSchemePoint.sectionEvaluation_ne_zero_iff_mem_basicOpen`

### PrincipalAffinePointEquivAudit: 8 exact named targets

- `ArithCoh.Archimedean.AffineSchemePoint.sectionEvaluation_mapOfLE_basicOpen_ne_zero`
- `ArithCoh.Archimedean.AffineSchemePoint.basicOpenPointMap`
- `ArithCoh.Archimedean.AffineSchemePoint.basicOpenPointMap_bijective`
- `ArithCoh.Archimedean.AffineSchemePoint.basicOpenPointEquiv`
- `ArithCoh.Archimedean.AffineSchemePoint.basicOpenPointEquiv_apply_coe`
- `ArithCoh.Archimedean.AffineSchemePoint.mapOfLE_basicOpenPointEquiv_symm`
- `ArithCoh.Archimedean.AffineSchemePoint.sectionEvaluation_eq_div_of_fraction`
- `ArithCoh.Archimedean.AffineSchemePoint.exists_section_fraction`

### PrincipalAffinePointsAudit: 4 exact named targets

- `ArithCoh.Archimedean.AffineSchemePoint.isOpen_sectionEvaluation_ne_zero`
- `ArithCoh.Archimedean.AffineSchemePoint.principalOpenPointHomeomorph`
- `ArithCoh.Archimedean.AffineSchemePoint.principalOpenPointHomeomorph_apply_coe`
- `ArithCoh.Archimedean.AffineSchemePoint.isOpenEmbedding_mapOfLE_basicOpen`

### CommonPrincipalChartTransitionAudit: 21 exact named targets

- `ArithCoh.Archimedean.AffineSchemePoint.restrictChart`
- `ArithCoh.Archimedean.AffineSchemePoint.restrictChart_apply`
- `ArithCoh.Archimedean.AffineSchemePoint.mapOfLE_restrictChart_symm`
- `ArithCoh.Archimedean.AffineSchemePoint.restrictChart_regularCoordinate`
- `ArithCoh.Archimedean.AffineSchemePoint.analyticOnNhd_chartTransition`
- `ArithCoh.Archimedean.AffineSchemePoint.analyticOnNhd_chartTransition_both`
- `ArithCoh.Archimedean.AffineSchemePoint.isOpenEmbedding_mapOfLE_of_eq_basicOpen`
- `ArithCoh.Archimedean.AffineSchemePoint.analyticOnNhd_restrictChart_symm_eval_basicOpen`
- `ArithCoh.Archimedean.AffineSchemePoint.analyticOnNhd_restrictChart_symm_eval_of_eq_basicOpen`
- `ArithCoh.Archimedean.AffineSchemePoint.principalRestrictChart`
- `ArithCoh.Archimedean.AffineSchemePoint.analyticOnNhd_principalRestrictChart_symm_eval`
- `ArithCoh.Archimedean.AffineSchemePoint.analyticOnNhd_commonPrincipalTransition`
- `ArithCoh.Archimedean.AffineSchemePoint.exists_commonPrincipal_chartTransition`
- `ArithCoh.Archimedean.AffineSectionSubmersivePresentation`
- `ArithCoh.Archimedean.affineSchemePresentationCoordinate`
- `ArithCoh.Archimedean.affineSchemePresentationLineChart`
- `ArithCoh.Archimedean.affineSchemePresentationLineChart_apply`
- `ArithCoh.Archimedean.affineSchemePresentationLineChart_center_mem_source`
- `ArithCoh.Archimedean.affineSchemePresentationLineChart_center`
- `ArithCoh.Archimedean.analyticOnNhd_affineSchemePresentationLineChart_symm_eval`
- `ArithCoh.Archimedean.exists_commonPrincipal_presentationChartTransition`

### ComplexFibreChartCompatibilityAudit: 2 exact named targets

- `ArithCoh.Archimedean.complexFibre_exists_affineRegularChart`
- `ArithCoh.Archimedean.complexFibre_exists_pair_affineRegularCharts_compatible`

## 8. Failed attempts, warnings, and resource boundary

Failed attempts are preserved with their original run receipts, logs, guard
hashes, failed statuses and drained owned process groups. Their source hashes
may differ from the corrected accepted sources. A later successful check does
not relabel an earlier failure. The current preserved failures are:

- `AffinePointRestriction`: [failed log](../verification/focused-runs/AffinePointRestriction-20261006T050450.log), [failed receipt](../verification/focused-runs/AffinePointRestriction-20261006T050450.json); guard `.verification/guarded-hermitian-20261006T050450.json`. First observed failure: RequestProject/Archimedean/AffinePointRestriction.lean:78:4: error: Tactic `rewrite` failed: Did not find an occurrence of the pattern
- `AffineSchemeChartRestriction`: [failed log](../verification/focused-runs/AffineSchemeChartRestriction-20261006T051015.log), [failed receipt](../verification/focused-runs/AffineSchemeChartRestriction-20261006T051015.json); guard `.verification/guarded-hermitian-20261006T051015.json`. First observed failure: RequestProject/Archimedean/AffineSchemeChartRestriction.lean:31:36: error: Function expected at
- `PrincipalAffinePoints`: [failed log](../verification/focused-runs/PrincipalAffinePoints-20261006T051154.log), [failed receipt](../verification/focused-runs/PrincipalAffinePoints-20261006T051154.json); guard `.verification/guarded-hermitian-20261006T051154.json`. First observed failure: RequestProject/Archimedean/PrincipalAffinePoints.lean:56:8: error: Tactic `rewrite` failed: Did not find an occurrence of the pattern
- `AffineSchemePresentationChart`: [failed log](../verification/focused-runs/AffineSchemePresentationChart-20261006T051915.log), [failed receipt](../verification/focused-runs/AffineSchemePresentationChart-20261006T051915.json); guard `.verification/guarded-hermitian-20261006T051915.json`. First observed failure: RequestProject/Archimedean/AffineSchemePresentationChart.lean:35:9: error(lean.synthInstanceFailed): failed to synthesize instance of type class
- `ComplexFibreChartCompatibilityAudit`: [failed log](../verification/focused-runs/ComplexFibreChartCompatibilityAudit-20261006T052746.log), [failed receipt](../verification/focused-runs/ComplexFibreChartCompatibilityAudit-20261006T052746.json); guard `.verification/guarded-hermitian-20261006T052746.json`. First observed failure: Lean sampled RSS above 4.5 GiB

A separate dependency-pin attempt at 05:20:37 UTC was blocked before any
guard or compiler launched: the then-missing accepted receipt for
`AffineSchemePresentationChart` caused source-pin validation for
`AffineSchemePresentationTransitions` to exit with `FileNotFoundError`.
The subsequent [dependent check](../verification/focused-runs/AffineSchemePresentationTransitions-20261006T052351.log)
passed after the dependency was repaired and accepted. The private record
`.verification/PRINCIPAL_TRANSITION_PIN_BLOCK_20261006T052037.json` explicitly
identifies itself as an after-the-fact coordination transcription of the
terminal tool result, not a compiler receipt. It is preserved separately;
it is not counted as a sixth failed Lean run or as an accepted check.

All eighteen accepted logs emit **no compiler warnings**. The five failed
logs are preserved as failed evidence; the ordinary RSS-stopped audit log is
empty and is not counted as a source-elaboration error.

The ordinary profile remains one compiler slot, 4.5 GiB RSS ceiling
(4,831,838,208 bytes), 8 GiB admission threshold (8,589,934,592 bytes),
3.25 GiB live reserve (3,489,660,928 bytes), and 180 seconds. The ordinary
wrapper remains unchanged. All predecessor one-use allowances are consumed
and frozen; none was reused. The final two-target audit's fresh allowance was
approved at 05:28:55 UTC, consumed at 05:29:53.374910 UTC, and used exactly
once for unchanged source
`c6bad9b7f98a59be6afcca4de70a4928f6d98111962f7079ebaba3464012ef0a`.
The 180-second bound, one-compiler rule, 8 GiB admission and 3.25 GiB live
reserve were unchanged; other compiler and packing helpers were excluded
during that window. The successful audit's minimum sampled available memory
was 8,322,830,336 bytes, above the live reserve. Admission was checked
separately before launch.

The fresh private evidence is pinned in the completion manifest and verifier:
`.verification/PRINCIPAL_TRANSITION_AUDIT_7G_APPROVAL.json`,
`.verification/PRINCIPAL_TRANSITION_AUDIT_7G_ONE_USE.json`, and
`.verification/run_principal_transition_audit_7g_once.py`. The accepted guard
is `.verification/guarded-principal-transition-audit7g-20261006T052953.json`.
No subsequent attempt is authorized by the consumed marker.

Runtime-v2 external pre/post captures bracket `ComplexFibreRegularChart`
(suffix `20261006T0521`), `ComplexFibreChartCompatibility` (`20261006T0526`),
the failed ordinary actual-fibre audit (`20261006T0527`), and the accepted
fresh audit (`20261006T0529`). They are stored under
`.verification/archimedean-external/` and match the current complete external
qualification except for their verification timestamps.

## 9. Fail-closed reconciliation and frozen predecessors

The new verifier is `.verification/verify_principal_transitions.py`. Its
default and `--check-only` modes are read-only. `--write-manifest` is the
only writing mode and creates only the new completion manifest, after all
checks pass; it refuses to overwrite an existing manifest. It never runs
Lean or Lake, modifies a wrapper, or refreshes a predecessor manifest.

The verifier pins the exact eighteen sources and successful canonical
receipts; re-derives each recursive local import/source/toolchain tuple;
requires equality of canonical and run receipts; checks every compiled
artifact and the unique corresponding successful, error-free, fully drained
guard; and checks the exact named declaration-output cohort and every
standard-only named closure.
It checks the exact-source, prospective timing, one-use marker, limits,
wrapper pin and sole use of the fresh audit exception. It requires the
current runtime-v2 external import qualification together
with separately pinned pre/post captures bracketing each actual-fibre run.
All additional failed attempts must be explicitly preserved before final
acceptance. An incomplete cohort is a hard failure, not partial acceptance.

Four predecessor manifests remain byte-for-byte frozen, with their accepted
sources and compiled artifacts unchanged:

- [Smooth affine-local charts](../verification/SMOOTH_AFFINE_LOCAL_CHARTS_2026-10-06.json): `518795d168bc3606f7e7f086822ec460c94c15332ef6c6afa9290ab1b71425ed`
- [Affine complex points](../verification/AFFINE_COMPLEX_POINTS_2026-10-06.json): `84ec56956a56c0d69d21cab171e8db1e2f382b72c134a254f1aa8f821b1d1486`
- [First literal charts](../verification/ARCHIMEDEAN_LITERAL_CHART_2026-10-06.json): `0299f45aef050e2f6aaf2f68aafe8fd666edd8da7ce3c38d7719f6494f5d5e5d`
- [Finite Hermitian determinant completion](../verification/FINITE_HERMITIAN_COMPLETE_2026-10-06.json): `98f4b4e598826bdeddf8766026183e8f1be29968edaa88947f725d1ec97e3f28`

No earlier report is rewritten to attribute these newer constructions to its
checkpoint. The new result remains local compatibility on a common principal
refinement. Global point topology, full global overlap domains, an analytic
atlas or manifold, analytic compactness, coefficient-line/metric gluing, and
all downstream Dolbeault/current and determinant-regularization work remain
outside the result.
