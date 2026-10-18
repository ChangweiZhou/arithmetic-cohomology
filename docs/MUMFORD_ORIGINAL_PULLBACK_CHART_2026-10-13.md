# Actual pullback chart isomorphism: checked milestone

The original `pullbackChartIso` now checks through a narrow import path. For any scheme morphism and genuine chart cocycle on a covering family, it constructs the actual pullback sheaf isomorphism with the chart module of the pulled-back cocycle. Both inverse equations use the original pullback adjunction and glued frame maps; no comparison isomorphism is assumed.

The exact original generic chart-map gluing, product-cocycle and pullback-chart bodies passed three local Lean 4.28 producer checks unchanged. An ordinary audit printed four reports using only `propext`, `Classical.choice` and `Quot.sound`. The checked files are `ChartMapCore`, `ProductChartCocycleCore`, `PullbackChartCore` and `OriginalPullbackChartCoreAudit`.

Three compatibility facades retain their old imports and remaining declarations and reexport the extracted cores. They ship atomically to avoid duplicate declarations and remain uncompiled. Detailed verification records stay local.

Next: validate the actual line-frame cocycle representation, then specialize the checked original Cartier H0 comparison to the dualizing line and its square. Reference coordinates, the original H4 fixed-ideal squares, global descent, canonical Mumford section/orders and full DRR remain open.
