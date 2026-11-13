# Original Cartier common refinement and Green coefficient covariance

This checkpoint advances the point-fibre norm step in Faltings, *Calculus on arithmetic surfaces*, Theorem 1(iii), pp. 395–397, before arithmetic Riemann–Roch (Theorem 3, p. 405).

## Kernel-checked producers

- `CartierPointFrameRestriction`: the actual ideal section and genuine point-fibre coordinates commute with affine restriction; regularity and the restricted ideal equation are derived.
- `CartierPointCommonRefinement`: two original regular Cartier equations on different affine opens produce a common affine neighborhood and an actual unit multiplier; original point-fibre coordinates transform by its literal evaluation.
- `CartierPointSectionEvaluation`: the actual sheaf pullback coefficient evaluator equals the independently defined affine section evaluator used by principal analytic charts.
- `ChartCartierGreenChange`: the divided difference of a product parameter changes by the actual multiplier, including the pole by the derivative product rule. The defined regularized Green norm and squared metric coefficients consequently transform by reciprocal absolute value and reciprocal norm-square.

Four new producers and two direct audits passed, with ten standard-only axiom reports. One necessary missing artifact family for the unchanged published `ChartCartierGreenWeight` was restored. All other existing project dependency bytes match the parent tree. See the [receipt](../verification/faltings-common-refinement-green-change-20261012/receipt.json) and [source binding](../verification/faltings-common-refinement-green-change-20261012/source-binding.json).

## Remaining indispensable attachment

The analytic multiplier law must now be attached to the original principal-chart section evaluations and actual point-fibre coordinates. The current fibre is the ideal O(-p), whose frame norm uses the reciprocal Green coefficient. A genuine dual-fibre O(p) metric, its global descent, original determinant insertion isometry, insertion-order independence and theta descent are not asserted here. The insertion-defined Faltings metric remains separate from a later Quillen comparison.

The complete permitted branch build has not passed; this checkpoint certifies the listed exact producer and audit hashes under unchanged limits.
