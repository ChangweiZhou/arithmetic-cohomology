# The original affine closed-immersion stalk kernel

The vertical RR calculation needs the kernel of the actual fibre immersion on stalks, not just its section-ring quotient. This narrow producer supplies the affine localization step.

`ArithCoh.Faltings.Calculus.closedImmersion_stalkMap_kernel_of_isAffine` proves, for an actual closed immersion `f : X ⟶ Y`, affine `Y`, and `x : X`, that the kernel of `f.stalkMap x` equals the image of the actual `f.appTop` kernel under the original germ map. It derives the source/target prime compatibility and section-map surjectivity from the given scheme morphism. No desired kernel identity is assumed.

The algebraic input `surjective_localized_kernel` is proved by clearing denominators of the original surjective ring map. Both declarations are covered by an ordinary axiom audit. This module has only official Mathlib imports; no compatibility facade or broad project closure is included.

## RR connection and remaining boundary

The exact next consumer is the original finite-place fibre of the finite-flat Cartier divisor from `OriginalVerticalFibreSectionKernel`. Its already constructed section quotient can now be localized to the genuine fibre stalk, retaining the original map. Incoming `OriginalVerticalFibreAtPrimeKernel` and `OriginalVerticalIdealFromBase` at source pin `0f277054` supply source-only prime-local and ideal-sheaf comparisons. Their native scheme-stalk transport is precisely the edge addressed here; this check does not validate those separate modules.

The subsequent identification with the image of the original surface vertical ideal, the residue-weighted local lengths, and the arithmetic Euler-characteristic increment `hVertical` remain separate. This lemma alone does not discharge the RR increment. Horizontal same-insertion Green norms, canonical-area identification, the infinite increment and divisor decomposition are unaffected.
