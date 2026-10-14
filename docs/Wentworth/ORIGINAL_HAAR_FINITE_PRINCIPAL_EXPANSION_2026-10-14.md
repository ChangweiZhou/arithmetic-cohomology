# Original Haar finite determinant: principal-subfamily expansion

The exact producer `WentworthHaarFiniteDeterminantExpansion.lean` and its
ordinary two-report axiom audit passed on 2026-10-14 (Lean 4.28.0, pinned
Mathlib `8f9d9cff6bd728b17a24e163c9402775d9e6a365`). The reports contain only
`propext`, `Classical.choice`, and `Quot.sound`. This acceptance supersedes
the preserved candidate label in the exact checked source header.

For any finite family of vectors in the original probability-Haar circle
Hilbert space, `haar_finite_det_identity_add_expansion` identifies the
literal determinant of the identity-plus-pairing matrix with the sum of
its principal-subfamily pairing determinants. The companion
`haar_finite_det_sub_one_norm_le_principal_mass` bounds the nonconstant
part by the factorial/product masses of those subfamilies.

The proof reuses Mathlib's determinant multilinearity and block-triangular
determinant theorem, plus the previously checked original Haar coefficient
majorant. No matrix algebra or generic convergence theorem is reconstructed.

This supplies the finite matrix side of the existing convergent Haar
presentation series. Ordered-tuple counting, the finite-section limit,
arbitrary presentation independence, and identification with the original
physical primed jump zeta determinant remain separate connections. The
earlier small-mass tuple/degree convergence is already checked. No broad
branch build or compatibility-facade acceptance is asserted here.
