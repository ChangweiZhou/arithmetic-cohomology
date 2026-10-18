# Actual Cartier-parameter analytic bridge

This is an indispensable local bridge toward the actual Green norm on a Cartier point fibre in Faltings, [Calculus on arithmetic surfaces](https://doi.org/10.2307/2007043), Theorem 1, pp.395–397. The already published Green reciprocity checkpoint is `5ce523c3`.

On a genuine principal refinement of the original smooth complex curve's retained affine chart, `complexFibrePrincipalCotangentEvaluation_D` proves that the actual point-tensor evaluator sends `1 ⊗ D(t)` to the literal analytic derivative of the original structural section t. Its normalization on the original coordinate is already proved by the reused evaluator.

`complexFibrePrincipalChart_deriv_ne_zero_of_cotangent_span` then proves that this derivative is nonzero when the actual algebraic cotangent fibre is spanned by `1 ⊗ D(t)`. `complexFibrePrincipalChart_simpleParameter_factor` constructs the holomorphic unit explicitly as the divided difference, proving its analyticity, nonvanishing, and the literal factorization t(z)=(z−a)u(z).

The curve, scheme section rings, actual point-evaluation scalar action, original point tensor, and chart are retained. The algebraic spanning condition remains an explicit hypothesis; it is not hidden in a structure and is not claimed produced here. The next proof attaches the actual principal point ideal to remove that separate input. The original point-fibre norm and its evaluated-transition independence are still being constructed.

Verification: three clean focused local checks and five standard-only recursive axiom reports; 56 exact project sources. Eleven byte-exact already published inputs are imported from main `485685a93a72daab510f3e4e493d48908e799f46`. Their retained accepted artifact families were reused. Lean 4.28.0, pinned Mathlib `8f9d9cff6bd728b17a24e163c9402775d9e6a365`, one process, 6500 MB, 180 seconds per source, unchanged default proof limits. See the companion source-bound receipt.

The currently unaccepted point-fibre sources, the new point-ideal consumer, and external Section 2 drafts are excluded from this accepted closure. This checkpoint does not prove a Green fibre norm, determinant insertion isometry, Riemann–Roch, Noether, or the arithmetic divisor-series zeta results.
