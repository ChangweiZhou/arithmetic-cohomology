# Actual affine ideal-chart restriction

Status at 2026-10-04 06:27 UTC: the actual ideal-chart square and its three clean affine-section dependencies have passed focused Lean checks. The five-name type/axiom audit passed at 06:25:51 UTC. No full-project build is claimed.

## Checked endpoint

`ArithCoh.SerreLambda.idealAffineTildeIso_restriction` is proved for an actual scheme morphism `i : X ⟶ Y`, the existing hypothesis `(immersionIdealSheaf i).IsQuasicoherent`, affine opens `U,V`, and `h : V ≤ U`.

Write `ρ = Y.presheaf.map (homOfLE h).op`. The theorem is the actual sheaf-map equality

```text
(pullback (Spec.map ρ)).map (idealAffineTildeIso i U hU).hom
  ≫ idealTildeBaseChangeMap i h
=
(affineSpecPullbackRestrictionIso (immersionIdealSheaf i) hU hV h).hom
  ≫ (idealAffineTildeIso i V hV).hom.
```

Here `idealTildeBaseChangeMap` uses the tensor linearization of literal restriction on the actual embedding kernel. `affineSpecPullbackRestrictionIso` is the canonical restriction/pullback comparison for the actual affine chart triangle. The chart comparison is the existing `idealAffineTildeIso`; compatibility is proved, not assumed.

## How the actual maps are identified

The affine section comparison is evaluated as a morphism of additive groups before taking elements. Its canonical chart map gives the original sheaf restriction. The existing pullback unit comparison then gives `affineSpecPullbackUnit_sections`.

The genuine kernel section isomorphism identifies that section restriction with `idealKernelRestrictionHom`. The existing affine tilde comparison takes the geometric unit to the actual tensor unit, and `idealAffineTildeIso_unit` identifies its coordinates. Injectivity of the actual adjunction correspondence proves the displayed sheaf-map equality.

The affine-section implementation is partitioned into `ExtAffineSectionCoordinates.lean`, `ExtAffineChartRestriction.lean`, and the original `ExtAffineSectionRestriction.lean` entry point. This preserves the actual definitions and endpoint signatures while avoiding large simultaneous reductions. Diagnostic prefixes, milestones, and IO are outside the production import closure.

## Focused verification

- `ExtAffineSectionCoordinates`: passed 06:18:40 UTC.
- `ExtAffineChartRestriction`: passed 06:20:08 UTC.
- `ExtAffineSectionRestriction`: passed 06:21:17 UTC.
- `ExtIdealChartRestriction`: passed 06:24:56 UTC, empty diagnostic log, source and recursive inputs unchanged. Source SHA-256: `ea3629f24d417d8bbdea098214e08b07f54fdf086c850c52829a161b4078efe1`.

The exact named audit requests are:

1. `idealKernelBaseChangeMap_unit`
2. `affineSpecSectionsIso_forget`
3. `affineSpecRestrictionIso_hom_app`
4. `affineSpecPullbackUnit_sections`
5. `idealAffineTildeIso_restriction`

All five named closures contain only `propext`, `Classical.choice`, and `Quot.sound`. The audit source and recursive inputs were unchanged. Audit source SHA-256: `0a18c18afeb17e62a3f8eb972c5354ff022a788db64a9122fa1e1f60f3c94ecc`. The production source contains no placeholders or additional axioms.

## Checkpoint scope

This checkpoint contains 13 focused-passed Lean files, including three audit files. `ExtAffineChartAudit` checks three named closures for the actual local Ext chart comparison; `ExtChartNaturalityInputsAudit` checks seven actual ideal/tensor/unit closures; `ExtIdealChartRestrictionAudit` checks the five names listed above. All 15 named closures contain only the three standard axioms.

The earlier `S6_AFFINE_CHART_NATURALITY_AUDIT_2026-10-04.md` is the historical source audit and input checkpoint; this report records the completed ideal-chart result. Subsequent quotient-chart and global-conormal work remains in progress and is outside this accepted source checkpoint.

## Remaining geometric consumer

The next obligation is to transport this actual ideal-chart square through the existing tensor/conormal and source-quotient comparisons. It must show that the map induced by the existing `globalConormalChartIso` is the literal `Ideal.mapCotangent` map under affine restriction. The pure-tensor comparison is already proved in `ExtConormalTensorRestriction.lean`.

That geometric identification is needed to glue the already checked actual local Ext/conormal comparisons. Global geometric duality and the canonical integral determinant-line comparison remain open; this gate does not complete S6.
