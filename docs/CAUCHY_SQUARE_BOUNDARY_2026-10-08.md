# The actual Cauchy square boundary and shrinking limit

The two implementation modules and plain-import audits passed Lean 4.28.0. All 11 named axiom closures are exactly `propext`, `Classical.choice` and `Quot.sound`; the adjacent record gives source hashes and actual commands/timings. No full repository build was run.

`squareBoundaryIntegral r f` is the literal positively oriented sum of four interval integrals around the square [-r,r] × [-r,r]. Its integrability predicate lists those four actual edge integrals. It is not an assumed contour functional.

For r > 0, `squareBoundaryIntegral_inv` proves the boundary integral of z⁻¹ is exactly 2πi. The proof combines the four edge expressions, computes their actual interval integral using the arctangent formula, and retains the counterclockwise orientation.

The estimate `norm_squareBoundaryIntegral_div_sub_le` says that, when the weighted edges are integrable and ‖φ(z)−φ(0)‖ ≤ ε on r ≤ ‖z‖ ≤ 2r,

    ‖squareBoundaryIntegral r (fun z => φ(z)/z) − 2πi·φ(0)‖ ≤ 8ε.

Each edge has length 2r and reciprocal norm at most1/r; summing the actual integral estimates gives the factor8. The same proved boundary expression, not a replacement approximation, appears on both sides.

`tendsto_squareBoundaryIntegral_div` proves the shrinking-square limit for continuous φ. The stronger local-scope endpoint `tendsto_squareBoundaryIntegral_div_of_continuousOn` requires only continuity on closedBall0R for some R>0. Actual edge integrability near0 is derived from that continuity and the nonzero edge coordinates.

Together with the checked locally integrable Cauchy kernel and real rectangle Green formula, this supplies the inner-boundary term for the forthcoming fundamental-solution proof. The hole has the opposite orientation when subtracting it from an outer rectangle, so the eventual compact-support area identity has sign -πφ(0). That area identity, the rectangle assembly, and local dbar solvability are still separate proof obligations in this checkpoint. No analytic sheaf-cohomology or Quillen conclusion follows merely from this boundary calculation.
