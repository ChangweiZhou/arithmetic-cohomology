# Actual supported insertion quotient: checked H¹ attachment

2026-10-13, `codex/mumford-branch`.

The new `SupportedQuotientH1` proves vanishing of the actual first sheaf cohomology of the original supported restriction quotient and of the literal insertion cokernel. It uses the original canonical cokernel-to-supported-quotient isomorphism, including its established projection normalization.

For an original closed immersion `D → X` and a module sheaf on `X` with genuine local rank-one frames, pullback frames produce quasicoherence on `D`. The checked affine denominator argument produces localization and affine H¹ vanishing. The actual closed direct-image injective presentation then transfers vanishing to `X`. A finite support morphism `D → B` with affine `B` supplies the required affineness of `D`. The usual `HasExt` and support `EnoughInjectives` instances are explicit; no vanishing premise is supplied.

## Validation

Three producer files and two ordinary audit files passed focused Lean 4.28 checks. Their seven endpoint reports use only `propext`, `Classical.choice`, and `Quot.sound`. The unchanged affine-denominator prerequisite also passed. Detailed source-bound records remain local.

The two compatibility facades `ProjectiveFiniteness/AffineQuasicoherent` and `RelativeCanonical/PullbackLocalFrames` are shipped atomically with the extracted cores to preserve declaration names and every old public import. Their remaining declarations are unchanged; the facades themselves remain **uncompiled**. The localization core replaces one unavailable broad-header rewrite by its direct restriction-identity proof. No broad project build is claimed.

## Remaining work

This closes the degree-one support-vanishing input. Actual two-step finite-model insertion, finite-projective H⁰, determinant/connecting-map coherence, and arbitrary-line presentation independence still require their own geometric attachments. The incoming H13 norm and trace candidates retain their stated uncompiled status. Global integral Mumford descent, the canonical exponent-13 section and its same-section divisor orders, and the final DRR metric comparison remain open.
