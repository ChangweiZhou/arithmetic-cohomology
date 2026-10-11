# Next round: relative duality, after C7 acceptance

This file is a scope boundary and proposed next proof target, not a claim that relative duality has been proved.

## What the next round may reuse

The S4 target is all-degree finite arithmetic-curve cohomology from genuine projective geometry, followed by the existing finite-projective two-term geometric model and abstract codifferent duality. Final S4 acceptance status and evidence belong in `SPARKIE_S4_C7_REPORT.md`.

The abstract dual complex is the reversed finite-projective complex

    RHom_{O_K}(P_L, d_K^{-1})[1].

Its construction and abstract character-duality equivalences do not identify it with the cohomology of a geometric dualizing sheaf.

## Separate next mathematical obligation

For an appropriately specified relative curve, construct or identify the relative dualizing object and prove a natural comparison with the actual derived global sections of the geometric dual. If additional hypotheses are needed for a relative dualizing sheaf (rather than a complex), state and prove their consequences explicitly. In particular, projective flat relative dimension one alone must not silently be treated as smoothness or as a Gorenstein hypothesis.

Only after this geometric comparison is proved may one identify the reversed model with

    RΓ(ω ⊗ L^{-1} ⊗ d_K^{-1}),

with the required shifts, trace normalization, base-ring linearity, and model independence checked against the existing abstract duality.

## Required future evidence

- Actual geometric objects and morphisms, not replacement structures containing the desired duality as a field
- Compatibility with the established projective-line benchmark
- Naturality in the line bundle and canonical comparison between chosen models
- Explicit torsion behavior over the integer ring
- Full repository build, fresh source scan, fresh endpoint axiom audit, and exact source/artifact identity

No relative-dualizing-sheaf, Grothendieck/Serre-duality, Hodge/Dolbeault, Quillen, DRR, or Stage-2 positivity implementation is part of S4.
