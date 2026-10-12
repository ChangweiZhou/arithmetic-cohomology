# Actual weak cutoff pairing and closed-chart directional derivatives

Four source checks passed under official Lean 4.28.0, 6500 MiB and 180 seconds per source, with five recursive axiom reports containing only propext, Classical.choice and Quot.sound.

## Proved producers

- `radialBoundaryCutoffTest_pairing_tendsto` proves the literal weak-gradient pairing converges to the outer-half-plane pairing, using the actual smooth radial cutoffs, their derived uniform gradient bound, and eventual exact first jets. The local-integrability compact-restriction specialization is also checked.
- `chartDbarClosedGraph_exists_weak_directionals` constructs both L2 weak directional derivatives of every element of the original independently defined closed chart dbar graph. It proves their test identities and the exact factor-four energy identity; no weak-gradient existence premise is added.

## Next indispensable attachment

Attach the original global Dirichlet minimizer and Euler equation to these local fields in genuine log-polar coordinates, retain its actual zero-inside constraint, and prove the weak odd reflection statement. That boundary regularity is needed for actual Fourier boundary modes and the H1 graph-core/domain result on the path to Proposition 3.5, Corollary 3.6, Proposition 5.1 and Theorem 1.3.

This packet does not establish the boundary H1 graph core, exterior DtN self-adjointness, determinant asymptotics or bosonization. Real L2 density alone is insufficient for that graph-core claim.

The source binding qualifies all 26 unchanged project inputs and the three build configuration files against exact published Git blobs. The four new checked sources are the only source additions. No complete branch build is claimed.
