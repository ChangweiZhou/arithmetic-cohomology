# Checked actual unit-square Fourier heat expansion

The complete heat sum of the computed unit-square Fourier spectrum is
proved equal to the actual square Gaussian G(4*pi*t), for every real t.
This is a term-by-term equality of the displayed eigenvalue formula and
the existing lattice summand, rather than an assumed spectral convention.

For 0 < t <= 1/(4*pi), the proved Gaussian expansion then yields

|H(t) - (1/(4*pi))/t - 0|
  <= [8*(2/(1-exp(-pi)))^2*exp(pi)/pi]*t.

Thus the full computed square spectrum has leading coefficient 1/(4*pi),
constant coefficient zero and an explicit positive-power remainder. The
constant eigenfunction is included. Together with the already checked
convergence and growth control, these are genuine analytic inputs to the
existing constructed-zeta machinery, rather than fields postulated to
make a continuation theorem applicable.

The exact producer and ordinary-import audit pass Lean 4.28.0 with two
standard-only transitive axiom reports and an upper-endpoint-time example.
The nine-project-module closure has one new producer. Accepted
predecessors are unchanged. Source hashes, bounded compiler logs and
genuine own-header no-build setup provenance are retained in
`verification/jorgenson-square-torus-heat-expansion-20261012/`.

This is a result about the actual complete Fourier sum and its computed
closed diagonal differential spectrum. Identifying the full geometric
smooth-domain operator/area measure and evaluating the Kronecker
regularized determinant are separate gates. The arbitrary complex-period
heat expansion is not asserted.
