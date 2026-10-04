# S6: actual quotient and source-ring conormal restriction

The actual quotient-chart conormal restriction square is checked. The source-ring restriction map and its literal generator law are also checked. All 12 named axiom closures in the accompanying audit use only `propext`, `Classical.choice`, and `Quot.sound`.

The comparison with the existing **global** conormal chart is still under construction. This checkpoint does not claim global Ext gluing, derived Serre assembly, or canonical integral `SERRE_lambda`.

## The actual square

For a scheme morphism `i : X ⟶ Y` and opens `V ≤ U`, write

- `B = Γ(Y,U)`, `S = Γ(Y,V)`;
- `I = ker(i.app U)`, `J = ker(i.app V)`;
- `ρ : B → S` for the original structure-sheaf restriction;
- `β : B/I → S/J` for its induced quotient map;
- `b = Spec.map β`, `r = Spec.map ρ`, and `qI`, `qJ` for the quotient Spec maps.

The literal quotient square gives `b ≫ qI = qJ ≫ r`. Let `E` be its canonical `pullbackComp / pullbackCongr / pullbackComp⁻¹` comparison. Let `cI` and `cJ` be the existing `affineIdealPullbackConormalIso` maps. The proved equality is

```text
b*.map(cI.hom) ≫ conormalTildeBaseChangeMap
  = E.hom ≫ qJ*.map(idealTildeBaseChangeMap) ≫ cJ.hom.
```

Its common source is `b* qI* tilde(I)` and target is `tilde(J.Cotangent)`. The map `conormalTildeBaseChangeMap` was defined independently from the literal `Ideal.mapCotangent`, by tensor linearization and the existing affine tilde/pullback comparison.

The endpoint is [`affineIdealPullbackConormalIso_restriction`](../RequestProject/SerreLambda/ExtAffineConormalRestriction.lean). Its only inputs are the actual scheme morphism and the inclusion of opens. It assumes no affine-open, closed-immersion, quasicoherence, or supplied compatibility hypothesis.

The proof uses the actual adjunction units. On an ideal element, the existing conormal comparison sends the original geometric unit to the literal class in `I/I²`. The square follows from those unit identities and the actual class-map restriction identity. The concrete theorem discharges every premise of the abstract unit calculation.

## Source-ring transport

For a closed immersion and affine `U,V`, the existing quotient/source-ring isomorphisms

```text
μU : B/I ≃ Γ(X,i⁻¹U),     μV : S/J ≃ Γ(X,i⁻¹V)
```

commute with the original source structure-sheaf restriction `σ`. The resulting Spec square is proved as `conormalSourceSpec_square`.

[`sourceConormalTildeBaseChangeMap`](../RequestProject/SerreLambda/ExtGlobalChartRestrictionMap.lean) uses exactly that square's canonical pullback comparison, followed by `μV*` of the independent quotient conormal map. Its checked [`sourceConormalTildeBaseChangeMap_generator`](../RequestProject/SerreLambda/ExtGlobalChartRestrictionGenerators.lean) evaluates it on every original conormal unit generator and returns the literal induced map on `I/I²`.

The existing source-ring chart comparison is also evaluated in [`affineSourceConormalIso_generator`](../RequestProject/SerreLambda/ExtSourceConormalGenerators.lean): for any surjective ring map, it sends the original pullback-unit section of an ideal element to the actual source-ring pullback unit of its class. These statements add no flatness or projectivity assumption on a sheaf `F`.

## Verification

- The 13 source/audit files listed in the [manifest](../verification/s6-conormal-quotient-20261004/manifest.json) have matching focused passing receipts and exact source/input hashes.
- The [12-name type/axiom audit](../RequestProject/SerreLambda/ExtConormalQuotientAudit.lean) passed on 2026-10-04 at 09:35:23 UTC. Its [complete output](../verification/s6-conormal-quotient-20261004/type-axiom-audit.log) prints the actual types and transitive axiom closures.
- The verification used the pinned Lean 4.28.0 environment and the unchanged single-compiler guard. This is focused verification, not a full repository build.
- Diagnostic-only files, interrupted attempts, and unfinished global-chart source are outside the accepted source cohort.

## Remaining consumer

The next theorem must identify the independently defined source-ring map with restriction through the **existing** `conormalAffineSpecIso` and `globalConormalChartIso`. The current global-chart generator proof has not yet obtained a passing receipt; its remaining issue is final type conversion.

After that actual chart comparison, the local Ext restriction maps must be assembled compatibly with the chosen-embedding normal determinant. Full geometric Ext gluing and Serre assembly remain separate obligations. The frozen S3B/Čech, torsion, finite-projective comparison, and shifted-dual results are unchanged.
