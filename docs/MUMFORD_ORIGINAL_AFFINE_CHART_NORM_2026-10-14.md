# Actual affine chart invertibility and multiplication: checked cores

The original affine chart-section localization proof, balanced multiplication bijectivity, and inverse-cocycle invertibility proof have passed focused Lean checks. Their scalar-restricted counterparts `rs_chartSec_invertible` and `chartMulEquiv` use the literal global section modules and multiplication map.

The checked prerequisites are the existing `ProductChartCocycleCore` and `ChartSectionMultiplicationCore`, plus the exact cocycle block moved to `PositiveTwistCocycleCore`. The two final checked cores are `AffineChartSectionsCore` and `NormLineChartCore`. The two ordinary audits report six declarations each, using only `propext`, `Classical.choice`, and `Quot.sound`. All five producer checks and both audits passed. Detailed source-bound runtime records remain local.

The three compatibility facades `PositiveTwist`, `AffineChartSections`, and `NormLineTensor` preserve every old import and all unmoved declarations. Their moved mathematical bodies are exact. These broad facades have not been compiled; whole-project import compatibility remains unverified.

## Original-theorem connection

`rs_chartSec_invertible` supplies the original omega and omega-square coefficient-module invertibility; `chartMulEquiv` supplies their actual balanced multiplication equivalence after the original chart-cover and transition specializations. The same checked donor also supports native finite H0 on the genuine finite-flat Cartier support through its actual local-frame sheaf isomorphism and H0-to-sections map.

The native finite-H0 assembly and original omega carrier/chart specialization are separate receiving steps. The literal Q2/Q1/B determinant-ideal attachment, global Deligne/Mumford comparison, canonical section and orders, and metric comparison remain open. This packet makes no global Mumford or DRR completion claim.
