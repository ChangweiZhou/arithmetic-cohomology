# Finite determinants under the original plumbing sewing

`WentworthPlumbingFiniteFredholmSewing` proves four new statements about the actual `theta ↦ phi - theta` probability-Haar L² pullback from the checked plumbing isometry:

- `angleExchangeHaarIsometry_involutive`: applying the literal pullback twice fixes every original complex L² datum.
- `angleExchangeHaar_rankOne_pairing`: the actual adjoint/range transformation preserves each rank-one pairing.
- `angleExchangeHaar_finite_pairing_det`: every finite pairing determinant is unchanged.
- `angleExchangeHaar_finite_fredholm_matrix_det`: the same holds for each finite matrix `I + z * pairing`, for every complex `z`.

The involution proof uses the underlying almost-everywhere quotient and the original angular involution. No abstract sewing operator, arbitrary unitary assumption or numerical jump-ratio premise is supplied. The statements retain arbitrary finite index sets, so they apply to finite subfamilies of the original rank-one nuclear presentation.

Validation on 2026-10-13: producer and ordinary four-report audit passed in session 16127, ending 20:15:46 UTC, with only standard axioms. Lean 4.28.0, Mathlib `8f9d9cff6bd728b17a24e163c9402775d9e6a365`, default heartbeats, 180 seconds/source, 6500 MiB virtual memory and one thread. The three exact prerequisites were retained from the preceding original Haar sewing checks; no prerequisites or broad facades were rebuilt. Detailed setup, artifact and terminal evidence is retained separately. The inherited source-only wording records the candidate's earlier status; this note records acceptance of these exact bytes.

This is a finite determinant comparison for the physical angular sewing. It does not construct an infinite Fredholm determinant, establish its convergence or presentation independence, identify the global plumbed-surface jump operator, or equate its determinant with the primed zeta determinant. Those remain the next analytic connections to the paper's coefficient.
