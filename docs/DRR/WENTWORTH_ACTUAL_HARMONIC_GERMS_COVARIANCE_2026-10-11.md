# Actual exterior harmonic germs and multiplier covariance

This checkpoint connects the constructed constrained minimizer to the literal scalar harmonic equation on the original curve. It is part of the exterior boundary problem on the [Wentworth paper critical path](WENTWORTH_PAPER_CRITICAL_PATH_2026-10-11.md), leading to [Proposition 3.5](https://math.umd.edu/~raw/papers/bose.pdf), Corollary 3.6, Proposition 5.1 and Theorem 1.3.

## Constructed harmonic germs

For every original globally smooth scalar datum, the theorem constructs an element g of the actual closed differential graph that agrees with the datum a.e. on the fixed coordinate disk and has no larger original differential norm. At every point of every genuine positive frame target in the exterior of the closed disk, it supplies a smooth line coefficient s with exact a.e. identity

s = actual finite coordinate of the completed input / original positive partition cutoff.

Dividing s by the actual canonical unit coefficient gives a scalar whose literal Euclidean Laplacian vanishes on a neighborhood of that point. Both original weak equations are used: the Euler equation produces the analytic quotient of the derivative; the original graph equation produces the primitive with its pointwise dbar identity. The canonical unit metric then gives scalar harmonicity. No supplied harmonic exterior solution or global adjoint-domain assumption is used.

The existence endpoint retains the fixed-disk variation membership and energy bound. Its default elaboration limit was respected by using the same explicit graph scalar-space instance as the original minimizer and a smaller existential adapter.

## Actual multiplier covariance

The genuine smooth scalar L2 multiplier now commutes with the original finite-coordinate maps. First the exact chart identity is proved on original smooth scalar sections, including the compact support truncation. Continuity and the proved density of the original smooth unit-line core extend the equality to every element of the actual unit-line completion. On each full positive original frame target, the multiplier is literally the smooth scalar composed with the inverse chart.

This provides the coordinate identity needed to reconstruct a global smooth scalar from an exterior-supported L2 cutoff, while retaining equality in the actual scalar-area L2 space.

## Verified scope

Four new Lean sources, four successful focused checks, and eight standard-only axiom reports. The exact source union contains 246 files; all 242 dependencies are unchanged sources already published on the Wentworth branch. The receipt records source hashes and source-matched logs. One compiler thread, 6500 MB, 180 seconds per source and default heartbeat limits were used; no hosted CI was requested.

Global smooth harmonic exterior realization and the radial real-trace approximation are still separate consumers. The real trace range must be proved dense in actual real-valued circle L2 before complexification. This checkpoint does not assert full-L2 boundary solvability, Proposition 3.5, determinant asymptotics or bosonization.
