# Original physical Green chart prefix

The exact existing sources `TestFunctionDerivative`, `ChartWirtinger` and `ChartForms` passed fresh focused Lean 4.28.0 checks on 2026-10-14. They are byte-for-byte the source bodies already on `codex/wentworth-branch`, also matching their successful October 6 direct compiler receipts. No mathematical body or hypothesis was replaced.

## Checked endpoints

The genuine compactly supported smooth chart derivative is continuous, its exact Wirtinger coefficient is `(D_1+i D_i)/2`, and the ordinary `(1,i)` orientation gives `dbarz ∧ dz = 2i`, with the reversed wedge giving `-2i`. The audit checks both derivative application laws, the literal chart dbar, conjugate-coordinate derivative, both wedge signs and the complementary wedge coefficient.

The three producer calls took 8.93 s, 7.30 s and 5.61 s. The ordinary seven-report axiom audit took 6.98 s. Every report contains only `propext`, `Classical.choice` and `Quot.sound`; there is no `sorryAx`. The limits were 180 seconds per source, 6500 MiB, one thread and at most 200,000 heartbeats. The pre-existing unused `map_mul` simp-argument warning in ChartForms was left unchanged. No full-branch build or CI run is claimed.

## Exact original receiver edge

This prefix is on the existing dependency chain:

`TestFunctionDerivative -> ChartWirtinger -> ChartForms -> ChartWirtingerCovariance -> ChartComplementaryWirtingerCovariance -> ChartScalarAdjointCovariance -> ComplexFibreSmoothScalarFormalAdjoint -> ComplexFibreSmoothScalarAdjointPairing -> ComplexFibreSmoothScalarAdjointDomain -> ComplexFibreSmoothScalarLaplacian -> ComplexFibreSmoothScalarGreenIdentity -> ComplexFibreScalarExteriorGreenBulk`.

The target remains `complexFibreSmoothScalar_exterior_green_bulk` on the original projective arithmetic-curve complex fibre, its smooth area density and frame partition. Its assumptions retain the actual marked chart, compact coordinate set inside that chart and literal vanishing of the constructed Laplacian outside its inverse-chart image. Neither a Green equality nor energy positivity is supplied as a new hypothesis.

## Gap status

This removes a current executable prerequisite gap for critical join 1, “Actual relative RQ on the geometric mean-zero carrier,” in the [authoritative register](../DRR/WENTWORTH_BISECTION_GAP_REGISTER_2026-10-12.md). It does not add a new geometric theorem or invalidate the exact historical Green/continuation successes. The remaining Green and continuation dependencies still require targeted restoration or validation. The original geometric RQ attachment, global metric and outward normals, and physical primed-zeta/Fredholm comparison remain open.

A separate literal eight-vector RQ receiver is still uncompiled preparation and is not part of this checked publication. No compiled artifact or unfinished proof candidate is included.

The compact [check receipt](../../verification/wentworth-physical-green-chart-prefix-20261014/receipt.json) and [seven axiom reports](../../verification/wentworth-physical-green-chart-prefix-20261014/audit.log) bind this focused result to its exact source hashes.
