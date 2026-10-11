# Genuine collar mean and constant Fourier mode conservation

Four new Lean sources; five standard-only recursive axiom reports. All inherited sources match the published Wentworth branch exactly. Focused checks use Lean 4.28.0, Mathlib 8f9d9cff, one thread, 6500 MB, 180 seconds per source and default heartbeats. No hosted CI or whole-repository build.

The actual angular mean of a real C² field changes by the integral of its actual longitudinal derivative. For a periodic harmonic collar this integrated derivative is constant, derived from the proved bilinear Green formula with the literal constant-one test. Zero total outer derivative therefore preserves the mean; no zero-average hypothesis is imposed on the boundary values.

The zero Fourier coefficient of the genuine circle trace is exactly the angular mean divided by 2*pi. For a Cartesian field harmonic on the specified logarithmic annulus, a zero actual Laplacian integral over the outer disk therefore gives equality of the two boundary zero modes. Physical radii are exp(a), exp(b), while circle measure remains dtheta/(2*pi).

This is the local mean-conservation calculation in Wentworth Lemma 3.4, page 344, https://www.math.umd.edu/~raw/papers/bose.pdf. The separately checked original compact-cap consumer derives its required zero bulk from the genuine global constant-one Green identity; that consumer retains the existing publication hold and is excluded here. No arbitrary Sobolev exterior solvability, global DtN operator, or completed bosonization formula is asserted.
