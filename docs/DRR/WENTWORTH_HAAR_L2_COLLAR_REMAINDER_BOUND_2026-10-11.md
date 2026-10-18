# Wentworth §3 — genuine two-sided Haar-L² collar remainder estimate
2026-10-11, branch codex/wentworth-branch

## Constructed analytic object

For an actual C² real periodic log-polar field u, the original
smooth boundary trace and longitudinal normal live in the genuine
circle Haar-L² Hilbert space H. The previous theorem proved that the
smooth value trace lies in the maximal two-sided Fourier |D| domain.

Define the ACTUAL smooth collar Robin Fourier remainder vector

    q_t(u) := -longitudinalTrace(u,t) - absD(boundaryTrace(u,t)) ∈ H.

No arbitrary Q parameter and no geometric boundary regularity
hypothesis is introduced.

## Quantitative result from the actual Wronskian

For  a ≤ b  and the literal harmonic PDE on [a,b]×[0,2π], the
previous geometric decaying cosine/sine tests and the normalized
Haar coefficient bridge give the complex, signed Fourier identity

    coeff_n(q_a) = exp(|n|(a-b)) coeff_n(q_b).

Every multiplier is in (0,1]. The proof then applies the PINNED
Mathlib lp² finite-sum norm comparison and the genuine two-sided
circle Fourier isometry, obtaining

    ||q_a||_H ≤ ||q_b||_H
             ≤ ||longitudinalTrace(u,b)||_H
                 + || |D| boundaryTrace(u,b) ||_H.

This is quantitative at the full L²-vector level, not merely a
single Fourier test. The final inequality follows from the
literal definition of q_b and the triangle inequality.

## Original compact fibre specialization

For f in the ACTUAL original smooth REAL harmonic exterior space,
the two constructed Cartesian disk fields with different cutoffs
have identical physical-circle values AND logarithmic normals.
The source combines the proved cutoff-independence theorem with
the original geometric log-collar Laplacian to deduce

    ||q_a(f; cutoff_a)||_H
       ≤ ||q_b(f; cutoff_b)||_H
       ≤ ||normal_b||_H + || |D| trace_b ||_H.

All circle radii, Haar measure normalization and positive/negative
Fourier indices are retained. No outside abstraction replaces
the original geometric exterior.

## Exact remaining obstacle

This is an outer-DATA estimate; it does NOT bound Q_geom by the
INNER boundary value norm and does not establish the bounded
operator on L². The needed new analytic PDE estimate controls
the actual outer normal trace and outer weak H¹ trace by the
inner L² forcing uniformly on the original harmonic extension
domain. A distance-positive collar can supply smoothing, but
an actual elliptic interior/Poisson bound must still be proved
and connected to the closed DtN graph. The previous closed
shifted-range deficiency and BFK determinant gates remain open.

## Verification and acceptance

Only source-level Lean proof candidates are authored. No Lean/lake
binary or pinned Mathlib cache is available locally; no actual
kernel elaboration, build or #print axioms was run.
Do not count this milestone as kernel-certified. No GitHub
Actions minutes were consumed; commit marked [skip ci].
