# Actual scalar coordinate bridge for Wentworth

Six new Lean sources and twelve standard-only recursive axiom reports. Focused local Lean 4.28.0 checks use pinned Mathlib 8f9d9cff, one thread, 6500 MB, 180 seconds per source, and default heartbeats. This is not a whole-repository build. No hosted CI was started.

## Constructed geometry

An original globally smooth scalar on the original smooth complex fibre has a constructed compactly supported smooth plane representative equal to its original chart coefficient on a neighborhood of any compact subset of the original chart target. Its actual first and second real derivatives agree there. This uses a proved compact cutoff and the genuine original coefficient smoothness.

The scalar Hessian trace from Faltings' local normalization is exactly Mathlib's Euclidean Laplacian. After the explicit real-linear complex/product coordinate map, its real part is the literal Cartesian Laplacian used in Wentworth's checked disk Green identity. The product norm is not claimed to be the complex Euclidean norm.

For real scalar functions, the actual half-normalized Wirtinger dbar coefficient has squared norm exactly one quarter of the actual Cartesian Dirichlet energy. The real-valued hypothesis matters: no such pointwise identity is asserted for arbitrary complex scalar functions.

## Source and normalization

This closes the coordinate-normalization prerequisites for the compact-cap argument underlying Wentworth, Lemma 3.3, pages 343–344, https://www.math.umd.edu/~raw/papers/bose.pdf. Existing circle conventions remain complex L² with probability Haar dtheta/(2pi), physical arclength epsilon dtheta, and the radius-scaled inward/exterior signs stated in the disk/collar modules. The one imported accepted Faltings source, ChartWirtingerLaplacian, is byte-verified against f919126be86b4d0e6d0f78a5b9cd4bf386148830; no existing source is overwritten.

## Remaining obligations

The compact extension here starts with an original globally smooth scalar. It does not construct a global smooth extension of arbitrary exterior harmonic data across a puncture. The actual compact-cap Green subtraction is separate and retains its original global Green dependency's publication hold. General exterior Sobolev/DtN realization, its relation to the existing one-sided real operator model, and the bosonization/DRR conclusion remain open.
