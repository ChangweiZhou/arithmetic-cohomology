# Exact original coordinate-cover deck kernel

`ForwardSpinCoverExactDeckKernel` and its ordinary audit passed two bounded checks on 2026-10-13, with six standard-only axiom reports. The historical candidate header remains in the exact checked source; this note gives its current status.

The genuine circumference-one circle has exactly two points killed by doubling. The original deck half-turn is nonzero. For each original x/y/diagonal primitive-period map, `originalCoverToBaseTorusHom_kernel_exact` proves its kernel is exactly zero and that deck half-turn, `originalCoverToBaseTorusHom_surjective` constructs preimages, and `originalCoverToBaseTorusHom_fibre_exact` classifies every fibre. The diagonal shear is retained throughout.

Original definitions and statements are unchanged. Repairs use current official import paths, the already checked public deck-order-two theorem, and explicit scalar/zero-function/additive normalization. No degree or exact-kernel hypothesis is supplied. Detailed source/setup/artifact/terminal records remain local.

Next is transport to the literal physical complex quotient map `[z]cover → [z]base` and its associated sign-line fibres. Local covering charts, intrinsic form metrics and canonical Quillen normalization remain separate; this note claims no full-branch build.
