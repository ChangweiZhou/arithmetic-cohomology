# Sparkie S5A: projective-space Serre duality

Status: implementation in progress; not accepted.

Base proof commit: 97ee96adfef2ba5f5631688156936de84533f0aa.
Base tree: b1dca7a1ca4aa1aa846615f6fcf438523b3afc18.
Mathlib pin unchanged: 8f9d9cff6bd728b17a24e163c9402775d9e6a365.

## Checked new statements
- The sole `ArithCoh.Projective.omegaPN` abbreviation of the actual canonical PNTwist O(-N-1).
- Its actual sheaf isomorphism with the existing P1 O(-2).
- The top Laurent index set for O(-N-1) has exactly one element.
- The normalized trace agrees exactly with the accepted actual top Cech-class map.
- Positive-dimensional normalized base-linear trace, explicitly extracting the coefficient indexed by the all-zero complementary index (Laurent exponents all -1).
- The normalized generator maps to one. The trace is a linear equivalence and is uniquely determined by that normalization.
- N=0: all integer twists have the actual one-coordinate Laurent coefficient equivalence, including negative twists; trace extracts X0^-1, and the resulting perfect pairing equals genuine multiplication followed by that trace.
- Explicit complementary monomial-index duality and identity matrix on coordinate modules; the actual cup/trace pairing is now proved to have this same identity matrix.
- Actual global sections induce O-linear multiplication sheaf morphisms and canonical-base-linear maps on every cohomological degree.
- Genuine twist multiplication agrees with homogeneous localization multiplication and explicit Laurent convolution (not pointwise multiplication on coefficient Finsupp).
- Explicit Laurent complementary monomials have literal identity pairing matrix under residue extraction.
- Actual multiplication on derived cohomology commutes with the existing Cech-class comparison.
- The genuine H0-by-Hq cup product is base-linear in both inputs.
- The ACTUAL cup/trace pairing has identity matrix in the H0 monomial and complementary top-Laurent bases, for every N>0 and nonnegative twist.

- The perfect base-linear Serre equivalence for nonnegative twists is constructed from those explicit bases, and its underlying map equals the actual cup/trace pairing (`serreDualityPN_induced`).
- The degree-zero cup product agrees with genuine multiplication of actual global sections.

- SD2 is the canonical evaluation reversal of SD1, and its values equal the actual cup/trace pairing.
- The packaged Serre equivalence is checked for every N, every integer twist, and every natural degree q≤N, using the true N=0 computation and the accepted middle/out-of-range vanishings. Explicit linear index transports retain the canonical base action.

- The finite-projective tensor-duality equivalence is checked without a coefficient-module basis, including evaluation on pure tensors, contraction, and contravariant naturality. Its application to actual coefficient sheaf cohomology is now checked in every degree q≤N and every integer twist, including actual naturality in coefficient maps. The positive-twist equivalence is also proved to equal evaluation on the real coefficient-sheaf morphism followed by the genuine twist cup/trace pairing on the spanning tensor-with classes.

Focused receipts are in verification/focused-runs/receipts. Source/import unchanged guards and exact emitted-artifact hashes accompany each successful receipt. No final build or final endpoint audit has yet been run for this round.

## Statement corrections
See docs/S5A_STATEMENT_AUDIT.md. Natural `N-q` requires q≤N. Arbitrary finite-complex cohomology need not be projective over a general base; SD3 therefore requires a derived formulation, not a false ordinary-Hom perfectness claim. These issues were communicated before implementing the affected endpoints.

## Work remaining
Precise P1 residue comparison; finite categorical sums of coefficient twists; derived finite-complex duality and signed chain adjointness; mandatory regressions; final build, fresh source and endpoint audits, and final hashes.

The coordinate-duality module is deliberately named as such until actual multiplication comparison is checked. Equal ranks or arbitrary coordinate isomorphisms are not reported as canonical Serre duality.
