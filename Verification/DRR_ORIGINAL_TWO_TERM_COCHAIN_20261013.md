# Original two-term cochain bridge

The literal two-term cochain carrier, its original map and full kernel/cokernel homology data, and the original extraction theorem pass under the pinned Lean/Mathlib environment. The ordinary audit reports only `propext`, `Classical.choice` and `Quot.sound` for all six endpoints. Three producers and the audit were checked; no project prerequisite was rebuilt.

`twoTermCochainMap_quasiIso_iff` identifies the actual categorical quasi-isomorphism with the existing integral kernel/full-cokernel criterion. `twoTermCochainMap_extract` and `twoTermHomOfCochainMap_map` preserve the original maps in both directions. No cokernel torsion is discarded and no new hypothesis is introduced.

The carrier and map/homology bodies were moved verbatim to narrow cores. `FullCechTruncation` and `TwoTermCochainMaps` retain all their old public imports and remaining declarations as atomic compatibility facades; these two broad facades were not compiled. The extraction producer changes only its import to the core.

This is the categorical input to the original finite-model/trace attachment. It does not construct the original curve's finite projective model, geometric residue trace, trace homotopy or analytic Serre/GAGA comparison. Detailed bindings and execution evidence remain local.
