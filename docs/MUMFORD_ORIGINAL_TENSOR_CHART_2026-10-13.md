# Original tensor chart: checked milestone

The original componentwise chart-section multiplication, its genuine sheaf tensor comparison `chartTensorIso`, and `sheafTensor_locallyRankOne` now pass focused Lean 4.28 checks. The tensor map is built on actual sections, proved bijective in the original chart frames, and sheafified. Local rank-one frames of the tensor product are derived from the two actual input lines.

Three exact-body cores and their ordinary five-endpoint audit passed on the first attempt. Reports use only `propext`, `Classical.choice` and `Quot.sound`. The unchanged SheafTensor prerequisite was reused from its source-bound successful check. Detailed verification records remain local.

The three old PNTwistMultiplication, ChartTensor and TensorLocalFrames facades retain their prior imports and re-export the moved declarations atomically. Those broad facades remain uncompiled; the remaining projective-twist declarations were preserved unchanged.

Next is the actual same-atlas tensor-square Cartier H0 presentation. Original omega/reference specialization, H4 fixed-ideal transport, global integral norm descent, canonical Mumford section/orders and full DRR remain open.
