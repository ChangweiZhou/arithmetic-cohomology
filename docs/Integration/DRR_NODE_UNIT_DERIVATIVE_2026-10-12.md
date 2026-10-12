# Original node unit-coordinate derivative: checked prerequisite checkpoint

The original polynomial unit rescaling and its actual nodal quotient map are now
packaged as algebra equivalences. The quotient equivalence is proved equal to
`unitChartNodeAlgHom`, so this checkpoint retains the original coordinate map.

The actual ambient map `unitChartAmbientMap` is constructed from the universal
Kähler differential map and the quotient morphism. Its value is proved for every
`c tensor D(p)`, then on the original `dx`, `dy`, and `df` generators. Thus the
map precedes the coordinate calculation.

The generic intrinsic `omegaModelSemilinearMap` independently constructs the
inverse-conormal/alternating-form tensor map and dual action. Its literal tensor
evaluation and original wedge compatibility are checked. The actual conormal
specialization and determinant-factor cancellation remain the next step.

Five producer files and four ordinary audits (thirteen standard-only reports)
passed the unchanged limits. No full branch build or completed unit-change
coherence is claimed. The one import narrowing preserves the entire original
mathematical body of `NodeChartUnit`.

[Exact checked source and evidence](../../verification/drr-node-unit-derivative-20261012/ACCEPTANCE.json)

[Inactive UNCOMPILED continuation snapshots](uncompiled-node-unit-20261012T1850/MANIFEST.json)

This continues the [signed branch-swap checkpoint](DRR_NODE_BRANCH_SWAP_2026-10-12.md).
General chart descent and global canonical-section gluing remain separate.
