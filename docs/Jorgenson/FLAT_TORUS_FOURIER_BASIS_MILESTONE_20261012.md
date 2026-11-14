# Checked quotient-torus Fourier basis bridge

The actual quotient torus `(R/Z)^2` has probability Haar measure. The new
producer identifies Mathlib's genuine continuous Fourier monomials with
the already differentiated complex plane waves under the real-coordinate
quotient map. This is an equality of actual functions on actual quotients.

The pullback identity yields the literal coordinate Laplacian eigenfunction
equation for every quotient monomial. Mathlib's complete Hilbert basis
`UnitAddTorus.mFourierBasis` consists precisely of their L2 classes; the
producer supplies this basis together with the differential equation of
each continuous representative.

The producer and its own-header audit pass Lean 4.28.0 against the pinned
Mathlib revision. All three transitive axiom reports are standard-only.
Two examples verify the constant quotient mode and its zero Laplacian.
The exact Fourier-mode predecessor is unchanged from `9c8190d8`.
Sources, bounded compiler records, logs and genuine no-build setup provenance
are retained in `verification/jorgenson-flat-torus-fourier-basis-20261012/`.

This provides quotient functions and an actual complete L2 basis. It does
not yet identify the geometric complex-period quotient, the volume/metric
normalization, the closed geometric Laplacian and its domain, or the
regularized Kronecker determinant. In particular the elliptic anchor
`a(1)=0` remains open. Only the exact accepted source hash supersedes the
historical candidate header. No full-branch build or paper endpoint is claimed.
