# Checked actual square-Gaussian two-term expansion

The nonzero integer frequencies have squared Euclidean norm at least one.
This elementary lattice gap gives an explicit exponential upper bound on
the full square-Gaussian sum minus its constant mode at times s >= 1.
The proof compares actual summands and sums an absolutely convergent
majorant; no asymptotic is supplied as a premise.

The already checked Poisson reciprocity then gives, for 0 < s <= 1,

|G(s)-1/s| <= [2*(2/(1-exp(-pi)))^2*exp(pi)/pi^2]*s.

Thus the actual isotropic two-dimensional Gaussian lattice sum has leading
coefficient one, constant coefficient zero, and positive remainder
exponent one. The explicit remainder follows from the quadratic lower
bound for the ordinary exponential, rather than an assumed limiting
expansion or a numerical approximation.

The six-project-module producer and ordinary-import audit pass Lean
4.28.0 with two standard-only transitive axiom reports and a time-one
regression example. All accepted Gaussian/Poisson prerequisites remain
unchanged. Exact hashes, bounded compiler records and genuine own-header
no-build setup provenance are retained in
`verification/jorgenson-square-gaussian-expansion-20261012/`.

The result is the actual square-lattice analytic expansion. Scaling it to
the explicitly computed square-torus heat convention, identifying geometric
area/smooth operators and evaluating the Kronecker determinant remain
separate gates. It does not establish the general complex-period expansion.
