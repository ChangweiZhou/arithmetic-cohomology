# Original Haar finite determinant and ordered-tuple coefficients

The exact `WentworthHaarFiniteTupleCoefficients.lean` producer and its
ordinary two-report audit passed on 2026-10-14 with Lean 4.28.0 and Mathlib
`8f9d9cff6bd728b17a24e163c9402775d9e6a365`. Both reports contain only
`propext`, `Classical.choice`, and `Quot.sound`. This acceptance supersedes
the preserved candidate label in the checked source header.

`haarFiniteDeterminantCoefficient_eq_principal_sum` groups the literal
ordered tuples by their image. Repeated indices have zero determinant;
an n-element subfamily has exactly n! parametrizations. This cancels the
same factorial as in the previously checked infinite Haar coefficient
formula, without changing the original vectors or pairing.

`haar_finite_det_eq_sum_tuple_coefficients` then identifies the actual
finite identity-plus-pairing determinant with the sum of these coefficients
through the finite index-set size. It reuses the accepted principal-minor
expansion and Mathlib's finite fibre sums, permutation count and determinant
reindexing theorems.

The finite and infinite formulas now have the same normalization. Their
finite-section limit remains to be attached using the existing summability
and mass bounds. Arbitrary presentation independence and identification
with the physical primed jump determinant remain separate. No broad branch
or compatibility-facade build is claimed.
