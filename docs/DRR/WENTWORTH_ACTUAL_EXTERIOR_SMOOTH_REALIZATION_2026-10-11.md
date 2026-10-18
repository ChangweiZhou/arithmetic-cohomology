# Actual smooth real harmonic exterior realization

This checkpoint constructs the original geometric harmonic fields needed for the exterior boundary problem on the [paper critical path](WENTWORTH_PAPER_CRITICAL_PATH_2026-10-11.md). The intended first major endpoint remains [Wentworth Proposition 3.5](https://math.umd.edu/~raw/papers/bose.pdf), followed by Corollary 3.6 (the limit 1/2), Proposition 5.1 and Theorem 1.3.

## Constructed objects

Fix logarithmic radii a < b such that the larger closed coordinate disk is contained in the actual original frame target. For every original globally smooth complex scalar datum f, the theorem `complexFibreScalarDirichletSmoothDatum_exterior_realization` constructs:

1. An element g of the actual closed differential graph. Its scalar-area L2 input agrees with f on the smaller disk, it satisfies the genuine Euler equation against every actual disk-vanishing variation, and its differential norm is at most that of f.
2. An original globally smooth real-valued cutoff chi, with values in [0,1], supported in the complement of the closure of the smaller disk and identically one on a neighborhood of the entire larger closed exterior.
3. An original globally smooth complex scalar F whose actual scalar-area L2 class is exactly chi times the completed scalar input of g.
4. Membership of the original smooth real projection Re(F) in the actual real harmonic exterior vector space at radius b. This is the literal pointwise reality condition and original scalar Laplacian equation on the complement of the open larger disk.

The larger radius gives a smaller closed exterior. No boundary trace identity at the constrained inner radius is asserted here.

## Proof connections

The cutoff is constructed on the actual compact complex fibre from its original smooth manifold and separated compact/open sets. It is independent of any supplied harmonic-extension model.

On the genuine exterior, the previously constructed smooth local representatives and exact multiplier-coordinate covariance provide local smooth representatives of the cutoff input. Outside the cutoff support its coordinate representative is literally zero. The original global reconstruction theorem then supplies F, retaining equality in the genuine scalar-area L2 completion.

To identify the differential equation, equality of the actual finite coordinates identifies F locally with the constructed scalar harmonic germ. Continuity upgrades the a.e. identity on each open chart ball to pointwise equality. Locality of the second derivative gives the literal Euclidean Laplacian equation. The original every-chart Laplacian formula then gives the global scalar equation. Finally the proved commutation of the original Laplacian with real projection gives the actual real harmonic exterior member.

## Verified scope

Ten new Lean sources, ten successful source-matched focused checks, and fifteen standard-only axiom reports are recorded in the accompanying receipt. The full exact source union is frozen; every dependency is already published on the canonical Wentworth branch. Compilation used one thread, 6500 MB, 180 seconds per source and default heartbeats, without hosted CI.

The next indispensable step is the anchored radial estimate for the genuine real boundary trace, followed by extension from the actual smooth graph core and trace locality. Applied to the difference between these constructed minimizers and the original smooth data, it must prove density of the actual inner trace range in real-valued circle L2. Complexification follows that real density proof. The bounded continuation object is the outer restriction, written E inverse in the paper.

Full-L2 solvability, Proposition 3.5, determinant asymptotics and bosonization remain unproved by this checkpoint.
