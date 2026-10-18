# Checked original regular-equation conormal charts

The original ListConormalBasis and the equation-normalized chart module now pass local Lean checks. RegularImmersionAtlas.conormalBasis is constructed from the actual weakly regular generating equations. quotientRingEquiv is the first-isomorphism comparison for the original closed-immersion coordinate map.

ConormalChartFrameCore constructs conormalSheafFreeIso on the actual source chart, using that basis and the canonical pullback comparison. No desired conormal basis, rank or frame is supplied as a conclusion-shaped premise. The only repair to the extracted mathematical bodies was a header import exposing the already checked pullback finality instance.

The ordinary four-report audit reports only propext, Classical.choice and Quot.sound. The unchanged ListConormalBasis producer is already present on this branch.

LCIAtlas and ChartAdjunction move these declarations atomically to the checked cores, preserving all prior imports, declaration names and remaining bodies. These two broad compatibility facades are explicitly UNCOMPILED; their finite-module and determinant-adjunction tails are not part of this acceptance.

Next: attach the chart frames to the literal global conormal of the original arithmetic embedding, discharging ideal quasicoherence with the checked closed-immersion theorem. Global determinant adjunction, canonical Mumford section, section orders and descent remain open. Detailed verification records remain local.
