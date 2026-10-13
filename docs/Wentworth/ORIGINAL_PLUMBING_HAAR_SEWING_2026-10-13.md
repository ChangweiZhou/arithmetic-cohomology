# Original plumbing Haar sewing: checked narrow integration

At Wentworth source pin `950425cc8d9d72356c6b501fc2a6921cf8c3e8e7`, the original balanced coordinate relation is `z_plus * z_minus = t`, with angular reversal `theta ↦ phi - theta` on `AddCircle (2π)`. Its literal pullback now checks as a complex-linear isometry of the original probability-Haar L² space, retaining both Fourier orientations and the zero mode. Euclidean arclength remains the separately recorded `2πr` normalization.

`WentworthPlumbingBalancedAngularCore` contains the unchanged eleven original coordinate/angular declarations. `WentworthPlumbingHaarSewingIsometryCore` contains the unchanged six original Haar/Fourier declarations; adding the official `Haar.Unique` import supplies the existing Haar negation-invariance instance. The two original module paths retain their public imports and remaining declarations as compatibility facades.

Validation on 2026-10-13 used Lean 4.28.0 and Mathlib `8f9d9cff6bd728b17a24e163c9402775d9e6a365`, with 180 seconds/source, 6500 MiB virtual memory and one thread. The original `WentworthCircleFourier` prerequisite and angular core passed in session 47596; the repaired isometry and ordinary audit passed in session 37027, ending 19:57:34 UTC. All seven ordinary axiom reports contain only standard axioms. Detailed source, setup, actual import-artifact, compiler and terminal bindings are retained separately.

The checked boundary is these three producers and the ordinary audit. The broad compatibility facades and whole branch were not compiled in this cut. Inherited source-only comments in moved original bodies describe their earlier status; this note records the exact later acceptance.

Next is finite rank-one determinant transport under this same physical Haar pullback. Infinite Fredholm convergence, the physical Neumann-jump attachment, and equality with the original primed zeta determinant remain separate requirements for the paper's coefficient. The previously checked actual-Riemann numerical jump model does not discharge those operator identifications.
