# Actual affine chart naturality audit

Publication note: this is the historical source audit and 05:29 input checkpoint. The completed ideal-chart square and its final verification are recorded in [S6_IDEAL_CHART_RESTRICTION_2026-10-04.md](S6_IDEAL_CHART_RESTRICTION_2026-10-04.md).

The local algebra compatibility round is published at `ec2bb6ddf40591b315efd6b05789fe6915de2fd0`. The next local chart construction, `ExtAffineChartComparison.lean`, has passed a focused check and the three-name `ExtAffineChartAudit`, whose closures use only standard axioms: it gives an actual tilde/pullback isomorphism from the chart Ext module to the existing `normalDetSheaf`. This audit identifies the precise remaining naturality statements needed to use that construction in geometric gluing. It does not claim global sheaf Ext or Serre duality.

## Existing actual maps

- `RelativeCanonical/IdealSections.lean:15`, `idealSectionsIso i U`, identifies sections of the actual sheaf kernel with `ker(i.app U)` via `PreservesKernel.iso` and `ModuleCat.kernelIsoKer`.
- `RelativeCanonical/AffineIdealModel.lean:19`, `idealAffineTildeIso i U hU`, identifies the restricted actual ideal sheaf with the tilde of that actual kernel module. It uses `fromTildeΓ`, `affineOpenSectionsLinearIso` and `idealSectionsIso`; its helper quasicoherence premise is already discharged for the arithmetic embedding.
- `RelativeCanonical/AffinePullback.lean:25`, `affineTildePullbackIso φ`, is the genuine natural isomorphism between sheaf pullback of tilde modules and tilde of scalar extension. It is constructed by uniqueness of left adjoints using the actual pushforward/section comparison. It is natural in the module for a fixed ring map.
- `RelativeCanonical/AffineConormalComparison.lean:15`, `affineIdealPullbackConormalIso I`, composes that isomorphism with `quotientTensorConormalEquivOverQuotient I`.
- `RelativeCanonical/AffineSourceConormal.lean:28`, `affineSourceConormalIso`, uses the canonical quotient-ring equivalence of the actual surjective structure-sheaf map.
- `RelativeCanonical/GlobalConormalCharts.lean:20` and `:42`, `conormalAffineSpecIso` and `globalConormalChartIso`, assemble these actual maps through restriction, pullback composition and the affine Spec identifications.

None of the inspected files states the resulting restriction square for two affine opens, or an element formula for `affineTildePullbackIso` on its adjunction unit. These are missing statements about the existing maps, not a reason to replace the maps.

## Smallest first square

For opens `V ≤ U` and an actual ideal-sheaf section `x` over `U`, prove

```text
underlying(idealSectionsIso i V (restrict x))
  = restrict(underlying(idealSectionsIso i U x)).
```

No affine, quasicoherence or closed-immersion hypothesis is needed for this first identity. Its first reduction is the categorical inclusion equation

```text
(idealSectionsIso i U).hom ≫ kernel_subtype
  = evaluation(U).map (immersionIdealInclusion i).
```

Mathlib supplies `PreservesKernel.iso_hom` and `ModuleCat.kernelIsoKer_hom_ker_subtype`, while `kernelComparison_comp_ι` identifies the remaining composite. Naturality of the actual sheaf morphism `immersionIdealInclusion i` then proves the displayed restriction equality after taking underlying ring elements. This also identifies the semilinear map on the actual chart kernel ideals.

## Tensor and conormal square

The conormal comparison can next be checked on the actual pure tensors. Existing `quotientTensorConormalEquiv_generator` sends `mk(a) ⊗ x` to `I.toCotangent (a • x)`. Existing `Ideal.mapCotangent_toCotangent` computes the actual induced conormal map on the same ideal representative. Together with the first restriction square, these give the concrete tensor/conormal square by tensor extensionality.

The new checked `equationConormalCoeffMap_eq_mapCotangent` and `equationConormalDualCoeffMap_wedge` then connect this geometric conormal map to the algebraic restriction theorem. The latter evaluates compatibility on every wedge, rather than only a selected normalized generator.

## Affine sheaf comparison

The already checked `SerreLambda/PullbackUnitCoherence.lean` supplies `pullbackUnit_comp_inv`, `pullbackUnit_comp_hom` and `pullbackUnit_restrict`. These are actual unit identities for the existing pullback-composition and open-restriction isomorphisms. They should be reused; no new general pullback-coherence layer is needed. The remaining new statement concerns the particular changing-ring affine tilde comparison.

Mathlib's `tilde.toOpen_res` and `tilde.toOpen_map_app` provide actual restriction and module-map naturality; `tilde.toOpen` is an `IsLocalizedModule` map on each basic open. `Scheme.Modules.fromTildeΓNatTrans` supplies naturality in the sheaf. These allow checking the remaining affine comparison on a basic-open basis once its actual unit/tensor formula is exposed.

The unresolved geometric consumer must identify the map induced by `globalConormalChartIso` under affine restriction with the actual `Ideal.mapCotangent` map just described. Only then can the already checked Ext/conormal restriction square be transported into the S5B chart frames and glued. Defining a new Ext line solely by transporting the known determinant-line cocycle would leave this naturality obligation unproved.

## Subsequent checked progress at 0529 UTC

The concrete inputs identified above have since been implemented and checked:

- `ExtIdealRestriction.lean`: the actual section-to-kernel isomorphism commutes with actual open restriction.
- `ExtConormalTensorRestriction.lean`: actual ambient restriction preserves the actual embedding kernel, and the existing tensor/conormal equivalence agrees with `Ideal.mapCotangent` on every pure tensor.
- `ExtAffineTildeUnit.lean`: the specific existing `affineTildePullbackIso` carries the actual geometric unit to the literal tensor unit `x ↦ 1 ⊗ x`.
- `ExtIdealAffineUnit.lean`: the inverse of the existing `idealAffineTildeIso` is the adjoint of the inverse actual section-to-kernel comparison.

`ExtChartNaturalityInputsAudit` passed with seven standard-only named closures. `ExtIdealBaseChange.lean` subsequently passed: it constructs the actual semilinear kernel restriction, its tensor linearization, the actual induced tilde map, and its unit formula.

The complete two-chart ideal diagram is drafted in `ExtIdealChartRestriction.lean` and remains unaccepted. Its exact dependency is the affine-section comparison in `ExtAffineSectionRestriction.lean`. The current reduction must compose the maps of underlying abelian-group sections before evaluating them, to avoid heterogeneous equalities between differently presented image opens. That source repair is under review after the light compiler guard interrupted the preceding attempts. No chart-restriction or global-gluing theorem is claimed from these input lemmas alone.
