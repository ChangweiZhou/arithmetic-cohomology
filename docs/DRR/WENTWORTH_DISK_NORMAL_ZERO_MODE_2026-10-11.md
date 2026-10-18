# Genuine disk normal zero Fourier mode

Two new Lean sources; three standard-only recursive axiom reports. All inherited project sources match the published Wentworth branch exactly. Checks use Lean 4.28.0, Mathlib 8f9d9cff, one thread, 6500 MB, 180 seconds per source and default heartbeats. No hosted CI or whole-repository build.

For an actual real C² field on the plane, the outward normal trace of the disk of radius exp(b) has constant Fourier coefficient equal to its Cartesian Laplacian integral divided by 2*pi*exp(b). The proof uses the actual bilinear disk Green theorem with the literal constant-one test, identified with Fourier mode zero. Circle L² uses probability Haar measure dtheta/(2*pi); the radius factor is retained. No harmonicity hypothesis is needed for the identity.

As a consequence, a zero actual Laplacian bulk gives zero mean normal. This is the local conservation identity needed for the compact exterior in Wentworth Lemma 3.3, pages 343–344, https://www.math.umd.edu/~raw/papers/bose.pdf. The separate original compact-cap consumer derives that bulk vanishing from the constant-one global Green test. That consumer retains an explicit publication hold on its original global Green dependency and is excluded here. No bounded exterior DtN operator, arbitrary Sobolev exterior existence, bosonization coefficient, or DRR completion is asserted.
