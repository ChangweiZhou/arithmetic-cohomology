# Six-parameter Fermat quartic slice

The human supplied the proposal

`X^4+Y^4+Z^4+a X^2Y^2+b X^2Z^2+c Y^2Z^2+d X^2YZ+e XY^2Z+f XYZ^2`.

This iteration addresses its exact algebraic tangent calculation, rather than
sampling six arbitrary monomials or assuming that the moduli map is dominant.

## Implementation

Namespace: `ArithCoh.Parshin.FermatQuarticSlice`.
Import `RequestProject.Parshin.FermatQuarticSlice.Family`.

`Poly` is the actual multivariate polynomial ring in three variables over Q.
`Quartic` is its full homogeneous degree-four submodule.
`jacobianDegreeFour` is defined as the actual intersection of that submodule
with the monomial ideal `(X^3,Y^3,Z^3)`; it is not defined by assuming the
desired quotient or dimension.

The proofs establish:

* `mixed_complete`: every degree-four exponent with each coordinate at most
  two is one of exactly the six proposed mixed exponents. Distinctness,
  degree and coordinate bounds are separately proved.
* `coordinates_zero_iff` and `coordinates_ker`: membership in the actual
  ideal is exactly vanishing of the six selected coefficients, on **every**
  homogeneous quartic polynomial.
* `coordinates_slice` and `coordinates_surjective`: the six-parameter
  polynomial slice supplies a right inverse to the coefficient projection.
* `quotientCoordinates`: an explicit linear equivalence

  `Quartic / jacobianDegreeFour ≃ Q^6`.

  `quotient_finrank` proves dimension six, and `quotientBasis` constructs a
  basis. These conclusions are derived from the actual polynomial/ideal
  computation, not from a dimension hypothesis.
* `fermat_partial` and `jacobian_eq_derivative_ideal`: the actual derivatives
  of `X^4+Y^4+Z^4` are `4 X_i^3`, and their ideal is the computed monomial
  ideal. The factor four is inverted over Q explicitly.
* `family_homogeneous`, `basepoint`, `family_injective`: the polynomial
  family is homogeneous, has the stated Fermat basepoint and has distinct
  equations for distinct parameter vectors.
* `orbitDirection_mem` and `slice_orbit_transverse`: for every rational
  3-by-3 matrix, the gradient contraction representing linear coordinate
  variation lies in the Jacobian ideal. Its intersection with the proposed
  six-dimensional slice is zero.
* `fermat_no_projective_critical`: after complex base change, no nonzero
  homogeneous coordinate vector annihilates all three actual partials.
  This is the algebraic projective Jacobian test at the basepoint.

## Assessment and next bridge

The proposed six directions pass the full quotient calculation. This makes
the proposal a useful candidate for studying general plane quartics, with
substantially fewer imposed symmetries than the earlier one-parameter family.

This package does not construct the family as a smooth proper curve over its
smooth parameter locus, its genus/canonical embedding, the Kodaira–Spencer
map, or a morphism to M_3. It therefore does not claim a Lean theorem of
dominance. The next geometric bridge is to identify this proved quotient and
gradient contraction with the embedded/abstract deformation tangent map,
then establish dominance from the resulting full tangent image in
characteristic zero. The Fermat stabilizer must be retained when comparing
the moduli stack with its coarse space.

Geometric dominance would not establish that every Q-curve is represented by
an integral six-parameter tuple, nor that a finite list of random parameters
establishes a uniform arithmetic estimate. The package supplies no values of
stable boundary D, Faltings height, analytic delta or W: the stable integral
model and actual metric comparisons remain necessary for those quantities.
In particular, a polynomial discriminant is not silently used as D.

## Verification

The adjacent focused-build log and hash receipt record the final checked
source closure, configuration and existing compiler wrappers.
`FermatQuarticSlice/Audit.lean` exhaustively traverses both implementation
modules, including generated declarations, and permits recursively only
`propext`, `Classical.choice`, and `Quot.sound`. This certifies the algebraic
scope described above; no moduli-dominance or metric theorem is added as an
axiom.

The focused build passed 3,125 jobs and the exhaustive audit checked 51
implementation declarations (35 quotient-module and 16 family-module
declarations). The final frozen-input gate validated the unchanged sources
and replayed Lake's successful audit result. All three local Lean files in
the import closure passed the source guard; only the three standard logical
axioms listed above occurred recursively.
