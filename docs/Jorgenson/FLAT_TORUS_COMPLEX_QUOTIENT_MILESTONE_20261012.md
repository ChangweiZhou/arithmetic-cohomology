# Checked actual complex-period lattice quotient

The actual inverse complex-period coordinates are reduced modulo the
integer subgroup to give a continuous additive map from the complex plane
to (R/Z)^2. Its kernel is proved, in both directions, to consist exactly
of m+(a+i*b)*n for integers m,n. This characterizes the actual period
lattice rather than assuming the desired quotient description.

The coordinate map is proved surjective using real representatives of
the two circle coordinates and the checked complex-period equivalence.
The first isomorphism theorem then constructs an additive equivalence
between the quotient by that explicit period lattice and the actual
unit-torus carrier used by the checked Fourier basis.

The two-project-module producer and ordinary-import audit pass Lean
4.28.0 with four standard-only transitive axiom reports and an arbitrary
integer-period regression example. The predecessor coordinate-metric
producer is unchanged. Exact source hashes, bounded compiler records and
genuine own-header no-build setup provenance are retained in
`verification/jorgenson-flat-torus-complex-quotient-20261012/`.

The continuity asserted here is for the coordinate map before passage
to the quotient. A homeomorphic/smooth equivalence, geometric area measure,
full smooth-domain Laplacian comparison and Kronecker constant remain
separate gates. No such identification is silently assumed.
