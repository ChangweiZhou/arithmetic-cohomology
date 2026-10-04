# S6: original global conormal chart restriction

The original global conormal charts now commute with the independently constructed restriction map on conormal modules. The exact public generator theorem and the full sheaf square are kernel-checked. All ten named closures in the focused audit use only `propext`, `Classical.choice`, and `Quot.sound`.

## Exact completed endpoint

`ArithCoh.SerreLambda.conormalAffineSpecIso_restriction` in [ExtGlobalChartRestriction.lean](../RequestProject/SerreLambda/ExtGlobalChartRestriction.lean) has these hypotheses: schemes `X, Y : Scheme.{0}`, a closed immersion `i : X ⟶ Y`, quasicoherence of the actual ideal sheaf `immersionIdealSheaf i`, and affine opens `V ≤ U` in `Y`.

Its equality is the original chart square:

```lean
(Scheme.Modules.pullback
  (Spec.map (X.presheaf.map (homOfLE (i.preimage_mono h)).op))).map
    (conormalAffineSpecIso i U hU).hom ≫ sourceConormalTildeBaseChangeMap i h hU hV =
(affineSpecPullbackRestrictionIso (immersionConormalSheaf i)
  (hU.preimage i) (hV.preimage i) (i.preimage_mono h)).hom ≫
    (conormalAffineSpecIso i V hV).hom
```

The source restriction map is the previously checked canonical pullback comparison followed by the independently defined sheaf map induced from literal `Ideal.mapCotangent`. The theorem has no assumed compatibility square and does not define that map by conjugating the charts.

The preceding `conormalAffineSpecIso_generator` retains its original explicit statement: the existing chart carries the original global class section of an ideal element to the actual quotient/source-ring pullback unit of its literal class in `I/I²`. The proof uses the existing six-factor chart, the actual pullback units, the original ideal-section coordinates, and surjectivity of `Ideal.toCotangent` to detect the final square on generators.

No flatness or projectivity assumption on a coefficient sheaf is introduced. The quasicoherence hypothesis here concerns the actual immersion ideal sheaf and is the existing hypothesis of the global chart isomorphism.

## Verification

Six production modules and two audit files have matching focused passing receipts. The original generator passed at 10:52:05 UTC, the full restriction square at 10:54:39 UTC, and the combined ten-name audit at 10:55:15 UTC on 2026-10-04. The compiler limits were unchanged. The final consumer source hash is `795348e8cb2fea1601e60c460f95a356cadec7ac1f74a23750735e5b09e8f322`.

- [Evidence manifest](../verification/s6-global-chart-20261004/manifest.json) lists every exact source hash and sanitized passing receipt.
- [Complete focused types and axiom closures](../verification/s6-global-chart-20261004/type-axiom-audit.log) include the original generator and actual full square.
- [Producer type and axiom audit](../verification/s6-global-chart-20261004/producer-type-axiom-audit.log) records the independently checked intermediate, with no extra compatibility premises.

The earlier failed conversion trials are not accepted proof sources and are absent from this publication. These are focused checks against the pinned Lean 4.28.0 environment and exact recursive project inputs; no full project build is asserted.

## Remaining S6 work

Conormal chart compatibility is closed. Geometric gluing of the genuine local Ext sheaves through their checked equation-change and localization maps remains open. The global geometric identification must then feed the actual derived Serre comparison. Canonical integral determinant transport, including its model-independence and trace compatibility, also remains open. This result is not a claim of full S6, canonical `SERRE_lambda`, or embedding independence.
