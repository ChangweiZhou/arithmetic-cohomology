# Original Haar presentation: finite determinant limit

`WentworthHaarFiniteSectionBounds` and `WentworthHaarFiniteSectionLimit`
passed focused checks with Lean 4.28.0 and Mathlib
`8f9d9cff6bd728b17a24e163c9402775d9e6a365`. The ordinary seven-report audit
passed on 2026-10-14; every report contains only `propext`, `Classical.choice`,
and `Quot.sound`. This acceptance supersedes the preserved candidate labels
in the exact checked source headers.

For the original probability-Haar circle Hilbert space, let u_k,v_k be a
given rank-one presentation with summable masses ||v_k|| ||u_k|| and total
mass m<1. The theorem `haar_finite_section_determinants_tendsto` proves that

    det(delta_ij + inner(v_i,u_j)), i,j in Fin N,

converges as N increases to `haarPresentationDeterminantSeries u v`.
These finite matrices truncate the given presentation's index set.

The proof identifies finite tuple coefficients with an explicit cutoff of
the original infinite tuple sum, proves their termwise limit and uniform
m^n bound, and applies Mathlib's existing Tannery theorem at the tuple and
degree levels. The earlier exact finite determinant expansion and factorial
normalization are retained unchanged.

This closes the finite-presentation determinant limit part of the earlier
W4 gap list. Arbitrary presentation independence, identification with the
intrinsic finite-rank operator determinant, and the original physical
primed-jump Fredholm/zeta comparison remain separate. The small-mass
convergence proved earlier remains in force; no broad branch build or
compatibility-facade acceptance is claimed.
