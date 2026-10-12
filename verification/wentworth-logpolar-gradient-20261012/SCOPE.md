# Actual logarithmic gradient-energy transport

Two exact checks passed under official Lean 4.28.0, 6500 MiB and 180 seconds per source. The ordinary-import audit has five recursive reports using only propext, Classical.choice and Quot.sound.

The literal differential of the logarithmic polar map sends any pair of real planar L2 fields to two L2 fields on every measurable injective angular subchart. Its pointwise rotation identity cancels the conformal factor against the actual positive area Jacobian. The sum of the transformed squared integrals is exactly the Cartesian energy on the image region, and is bounded by the original global energy. Unlike scalar L2 pullback, gradient transport requires no radial lower bound.

For actual smooth functions, the two formulas are exactly the derivatives of the logarithmic pullback. The theorem for arbitrary L2 fields proves their literal transformation and energy identity; it does not assume or claim that an arbitrary transformed field is already a weak derivative.

The exact union has 15 project sources: two new checked sources and 13 unchanged published prerequisites, plus three configuration files. This supplies the derivative bounds needed to transport a common smooth graph approximation. The weak chain rule, original Euler attachment, boundary regularity and boundary H1 graph core still require proof. No determinant or bosonization endpoint is claimed.
